{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSemanticEta where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Transport using (transportTransport⁻)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaNormal as L
import PureLambdaDirected as P
import GenerativeTelescope as S
import GenerativeReadback as R
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as U
import GenerativeAtCoherence
import GenerativeWarrants

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module W = GenerativeWarrants.Model Key Ticket Answers
  module B = W.B
  module D = W.D

  -- The second projection closes its instantiation; pairing opens the
  -- same instantiation. Their round trip preserves a particular warrant.
  pair-eta : ∀ {Γ a b} {s : S.Tel Γ} {A : S.Ty Γ (a L.⊗ b)} {p}
    (V : S.Valid s) (d : S.Has s A p) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    PathP (λ i → B.El A ρ (D.sound (L.eq-eta-pair p) ρ i))
      (W.evalW d ρ η) (W.evalW (R.preserves V (P.pairEtaS p) d) ρ η)
  pair-eta {A = S.sigma A B'} {p} V d ρ η i =
    fst w , transportTransport⁻ (W.atLine B' (L.firstT p) ρ (snd (D.eval p ρ))) (snd w) (~ i)
    where w = W.evalW d ρ η

  module Ch = GenerativeAtCoherence.Model Key Ticket Answers
  module F = Ch.F
  module G = F.G

  -- Evaluating the written contraction and then comparing it to weakening
  -- traces a triangle of family paths. All three edges carry generated
  -- receipts even when a reply witness has higher paths of its own.
  eta-square : ∀ {Γ a b} (E : S.Ty (Γ L.▻ a) b) (ρ : D.Env Γ) (x : D.Val a) (v : D.Val b) →
    let δ : D.Env (Γ L.▻ a)
        δ = D.extend ρ x
        r : L.Ren (Γ L.▻ a) ((Γ L.▻ a) L.▻ a)
        r = L.liftR {A = a} (L.wk {A = a})
    in Square (B.ren-family r E (D.extend δ x) δ (B.under-ren L.wk δ ρ (λ _ → refl) x) v)
         (λ i → B.El (C.eta-at E i) δ v)
         (sym (W.atLine (S.renTy r E) (L.var L.vz) δ v)) refl
  eta-square {Γ} {a} {b} E ρ x v i j = fst (square i j) v
    where
    δ : D.Env (Γ L.▻ a)
    δ = D.extend ρ x
    w : F.H.C.World
    w = (Γ L.▻ a) , δ
    r : L.Ren (Γ L.▻ a) ((Γ L.▻ a) L.▻ a)
    r = L.liftR L.wk
    E' = S.renTy r E
    z = L.var (L.vz {Γ = Γ} {A = a})
    -- Both occurrences of x receive the same variable's receipt. In
    -- particular this holds at a function arity, where x is callable.
    η : G.Env⁺ w δ
    η = G.extend⁺ {a = a} {x = x} (λ v → F.H.context δ (L.vs v)) (F.H.context δ L.vz)
    η' : G.Env⁺ w (D.extend δ x)
    η' = G.extend⁺ {a = a} {x = x} η (G.eval⁺ z η)

    restore : Path (F.Graph w b) (F.tagged E' η') (F.tagged E η)
    restore t = (λ y → B.ren-family r E (D.extend δ x) δ (B.under-ren L.wk δ ρ (λ _ → refl) x) y t)
      , F.ren r E η' η (B.under-ren L.wk δ ρ (λ _ → refl) x)
          (λ { L.vz → refl ; (L.vs n) → refl }) t

    square = isSet→SquareP (λ _ _ → F.graphSet w b) restore
      (λ t → F.tagged (C.eta-at E t) η) (sym (Ch.at-edge E' z η)) refl

  -- Transport the particular result of applying the weakened function to
  -- the fresh argument. At the far edge the first transport closes the
  -- application and the second contracts the duplicated binder.
  private
    close-eta : (Q : I → I → I → Type ℓ) (w : (z : I) → Q z i0 (~ z)) →
      PathP (λ z → Q z z i1) (w i0)
        (transport (λ j → Q i1 i1 j) (transport (λ i → Q i1 i i0) (w i1)))
    close-eta Q w = sym (transportRefl (transport refl (w i0)) ∙ transportRefl (w i0))
      ◁ (λ z → transport (λ j → Q z z (~ z ∨ j))
          (transport (λ i → Q z (z ∧ i) (~ z)) (w z)))

  -- A structural weakening theorem need only supply this single application
  -- of weakening. The square above accounts for all remaining casts.
  function-eta-from-weakening : ∀ {Γ a b} {s : S.Tel Γ} {A : S.Ty Γ a}
    {E : S.Ty (Γ L.▻ a) b} {f} (V : S.Valid s) (d : S.Has s (S.pi A E) f)
    (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    ((x : D.Val a) (h : B.El A ρ x) →
      PathP (λ i → W.wkLine (S.pi A E) ρ x (D.rename-eval L.wk f (D.extend ρ x) i) i)
        (W.evalW (U.weaken {A = A} d) (D.extend ρ x) (W.extendW η h)) (W.evalW d ρ η)) →
    PathP (λ i → B.El (S.pi A E) ρ (D.sound (L.eq-eta f) ρ i))
      (W.evalW d ρ η) (W.evalW (R.preserves V (P.etaS f) d) ρ η)
  function-eta-from-weakening {Γ} {a} {b} {s} {A} {E} {f} V d ρ η weak n x h = result x h n
    where
    domain = R.pi-domain (U.formation V d)
    moved = U.weaken {A = A} d
    called = S.app (R.pi-body (U.formation (S.snocV V domain) moved)) moved (S.var L.vz)

    result : (x : D.Val a) (h : B.El A ρ x) →
      PathP (λ i → B.El E (D.extend ρ x) (D.sound (L.eq-eta f) ρ i x))
        (W.evalW d ρ η x h)
        (W.evalW (subst (λ Q → S.Has (S.snoc s A) Q _) (C.eta-at E) called)
          (D.extend ρ x) (W.extendW η h))
    result x h = close-eta Q applied ▷ interpreted
      where
      δ : D.Env (Γ L.▻ a)
      δ = D.extend ρ x
      υ : W.WEnv (S.snoc s A) δ
      υ = W.extendW η h
      y : I → D.Val b
      y z = D.sound (L.eq-eta f) ρ z x
      Q : I → I → I → Type ℓ
      Q z i j = eta-square E ρ x (y z) i j
      applied : (z : I) → Q z i0 (~ z)
      applied z = weak x h (~ z) x (transport-filler (sym (W.wkLine A ρ x x)) h z)
      interpreted = fromPathP {A = λ i → B.El (C.eta-at E i) δ (y i1)}
        (λ i → W.evalW (subst-filler (λ X → S.Has (S.snoc s A) X _) (C.eta-at E) called i) δ υ)
