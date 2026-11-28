{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidDictionary where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Transport using (transportTransport⁻)
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeCutRealization
import GenerativeWarrants

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module C = GenerativeCutRealization.Model Key Ticket Answers
  module W = GenerativeWarrants.Model Key Ticket Answers
  module B = C.B
  module D = B.D
  module I = B.I

  private
    -- Each generated binding was created together with its own evidence.
    bill : ∀ {Γ} (s : S.Tel Γ) (w : I.World (B.worlds s)) →
      C.Due s (I.env (B.worlds s) w)
    bill S.root w = tt*
    bill (S.snoc s A) (u , x , h) = bill s u , h

    pay-bill : ∀ {Γ} (s : S.Tel Γ) (w : I.World (B.worlds s)) →
      fst (C.pay s (I.env (B.worlds s) w)) (w , refl) ≡ bill s w
    pay-bill S.root w = refl
    pay-bill (S.snoc s A) (u , x , h) = cong₂ _,_ (pay-bill s u)
      (transportRefl (transport refl h) ∙ transportRefl h)

    dictionary-snoc : ∀ {Γ a} (s : S.Tel Γ) (A : S.Ty Γ a)
      (ρ : D.Env Γ) (x : D.Val a) (η : W.WEnv s ρ) (h : B.El A ρ x) →
      fst (C.dictionary (S.snoc s A) (D.extend ρ x))
        (W.extendW {s = s} {A} {ρ} {x} η h) ≡ (fst (C.dictionary s ρ) η , h)
    dictionary-snoc s A ρ x η h i =
      fst (C.dictionary s ρ)
        (λ v → transportTransport⁻ (W.wkLine (S.lookup s v) ρ x (ρ v)) (η v) i) ,
      transportTransport⁻ (W.wkLine A ρ x x) h i

    read-bill : ∀ {Γ} {s : S.Tel Γ} (V : S.Valid s) (w : I.World (B.worlds s)) →
      fst (C.dictionary s (I.env (B.worlds s) w))
        (W.read-vars {s = s} (B.variables V) w) ≡ bill s w
    read-bill S.rootV w = refl
    read-bill {s = S.snoc s A} (S.snocV V d) (w , x , h) =
      cong (fst (C.dictionary (S.snoc s A) (D.extend ρ x)))
        (W.read-enter {s = s} {A} ν (B.formed ν d) w x h)
      ∙ dictionary-snoc s A ρ x (W.read-vars {s = s} ν w) h
      ∙ cong (λ y → y , h) (read-bill V w)
      where
      ρ = I.env (B.worlds s) w
      ν = B.variables V

  -- Fix the world AND its path to the receiving environment. The value of
  -- every dictionary entry moves along that very path, including at loops.
  dictionary-reads : ∀ {Γ} {s : S.Tel Γ} (V : S.Valid s) (w : I.World (B.worlds s))
    {δ : D.Env Γ} (p : Path (D.Env Γ) (I.env (B.worlds s) w) δ) →
    fst (C.dictionary s δ) (subst (W.WEnv s) p (W.read-vars {s = s} (B.variables V) w)) ≡
    fst (C.pay s δ) (w , p)
  dictionary-reads {Γ} {s} V w = J
    (λ (δ : D.Env Γ) p → fst (C.dictionary s δ) (subst (W.WEnv s) p η) ≡ fst (C.pay s δ) (w , p))
    (cong (fst (C.dictionary s ρ)) (substRefl {B = W.WEnv s} η) ∙ read-bill V w ∙ sym (pay-bill s w))
    where
    ρ = I.env (B.worlds s) w
    η = W.read-vars {s = s} (B.variables V) w

  evaluate-route : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (V : S.Valid s) (d : S.Has s A t) (w : I.World (B.worlds s))
    {δ : D.Env Γ} (p : Path (D.Env Γ) (I.env (B.worlds s) w) δ) →
    subst (λ (ρ : D.Env Γ) → B.El A ρ (D.eval t ρ)) p (fst (B.authored V d) w) ≡
    W.evalW d δ (invEq (C.dictionary s δ) (fst (C.pay s δ) (w , p)))
  evaluate-route {Γ} {s = s} {A} {t} V d w {δ} p =
    cong (subst (λ (ρ : D.Env Γ) → B.El A ρ (D.eval t ρ)) p) (W.read-term d (B.variables V) w)
    ∙ fromPathP (λ i → W.evalW d (p i) (subst-filler (W.WEnv s) p η i))
    ∙ cong (W.evalW d δ)
        (sym (retEq (C.dictionary s δ) (subst (W.WEnv s) p η))
          ∙ cong (invEq (C.dictionary s δ)) (dictionary-reads V w p))
    where η = W.read-vars {s = s} (B.variables V) w

  -- The receiver selects a realization from the supplied packet. Its own
  -- selected world and track compute exactly the slot-indexed semantics.
  run-dictionary : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (V : S.Valid s) (d : S.Has s A t) (δ : D.Env Γ) (due : C.Due s δ) →
    C.run V d δ due ≡ W.evalW d δ (invEq (C.dictionary s δ) due)
  run-dictionary {s = s} V d δ due =
    evaluate-route V d (fst chosen) (snd chosen)
    ∙ cong (λ b → W.evalW d δ (invEq (C.dictionary s δ) b)) (secEq (C.pay s δ) due)
    where chosen = invEq (C.pay s δ) due
