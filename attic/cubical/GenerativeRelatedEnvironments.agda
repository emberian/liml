{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRelatedEnvironments where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Transport using (transportTransport⁻)
import PureLambdaSyntax as L
import PureLambdaDenotation
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeNormalInversion as N
import GenerativeEmbedding
import GenerativeWarrants
import GenerativeConversionCoherence
import GenerativeStructuralTracks

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  open PureLambdaDenotation.Model Key Ticket using (Val; Env; extend)
  open GenerativeEmbedding.Model Key Ticket Answers using (El; convert-family)
  open GenerativeWarrants.Model Key Ticket Answers using (WEnv; wkLine; extendW)
  open GenerativeConversionCoherence.Model Key Ticket Answers using (unit; agrees)
  open GenerativeStructuralTracks.Model.Ren Key Ticket Answers using (conv-square)

  -- A common erased environment supplies only the values. Each variable
  -- also needs a written family conversion and a path of its actual warrants.
  Slots : ∀ {Γ} (s u : G.Tel Γ) (ρ : Env Γ) → WEnv s ρ → WEnv u ρ → Type ℓ
  Slots {Γ} s u ρ η ξ = ∀ {a} (v : L.Var Γ a) →
    Σ[ e ∈ (G.lookup s v G.≅ G.lookup u v) ] PathP (λ i → convert-family e ρ (ρ v) i) (η v) (ξ v)

  same-slots : ∀ {Γ} (s : G.Tel Γ) (ρ : Env Γ) (η : WEnv s ρ) → Slots s s ρ η η
  same-slots s ρ η v = C.eq-refl (G.lookup s v) ,
    subst (λ p → PathP (λ i → p i) (η v) (η v)) (sym (unit (G.lookup s v) ρ (ρ v))) refl

  -- Both newly bound and inherited evidence cross weakening before they
  -- can be read under the binder. The square pays that cost on each side.
  private
    weaken-line : ∀ {Γ a b} {A B : G.Ty Γ a} (e : A G.≅ B)
      (ρ : Env Γ) (x : Val b) (v : Val a) {h : El A ρ v} {k : El B ρ v} →
      PathP (λ i → convert-family e ρ v i) h k →
      PathP (λ i → convert-family (C.ren-eq L.wk e) (extend ρ x) v i)
        (transport (sym (wkLine A ρ x v)) h) (transport (sym (wkLine B ρ x v)) k)
    weaken-line e ρ x v path i = transport
      (λ j → conv-square L.wk (extend ρ x) ρ (λ _ → refl) e v (~ j) i) (path i)

  bind-slots : ∀ {Γ a} {s u : G.Tel Γ} {ρ : Env Γ} {η : WEnv s ρ} {ξ : WEnv u ρ}
    {A B : G.Ty Γ a} → Slots s u ρ η ξ → (e : A G.≅ B) (x : Val a)
    {h : El A ρ x} {k : El B ρ x} → PathP (λ i → convert-family e ρ x i) h k →
    Slots (G.snoc s A) (G.snoc u B) (extend ρ x) (extendW η h) (extendW ξ k)
  bind-slots {ρ = ρ} slots e x path L.vz = C.ren-eq L.wk e , weaken-line e ρ x x path
  bind-slots {ρ = ρ} slots e x path (L.vs v) =
    C.ren-eq L.wk (fst (slots v)) , weaken-line (fst (slots v)) ρ x (ρ v) (snd (slots v))

  -- Reading back an extension recovers the new witness at its original
  -- declaration. A receiver may have checked the weakened slot with
  -- another generated conversion. Both conversion paths agree there.
  bound-obligation : ∀ {Γ a} {s u : G.Tel Γ} {ρ : Env Γ}
    (η : WEnv s ρ) (ξ : WEnv u ρ) {A B : G.Ty Γ a} (e : A G.≅ B) (x : Val a)
    (h : El A ρ x) (k : El B ρ x) →
    Slots (G.snoc s A) (G.snoc u B) (extend ρ x) (extendW η h) (extendW ξ k) →
    PathP (λ i → convert-family e ρ x i) h k
  bound-obligation {ρ = ρ} η ξ {A} {B} e x h k slots =
    sym (transportTransport⁻ (wkLine A ρ x x) h)
    ◁ (λ i → transport (λ j → conv-square L.wk (extend ρ x) ρ (λ _ → refl) e x j i) (fresh i))
    ▷ transportTransport⁻ (wkLine B ρ x x) k
    where
    fresh : PathP (λ i → convert-family (C.ren-eq L.wk e) (extend ρ x) x i)
      (transport (sym (wkLine A ρ x x)) h) (transport (sym (wkLine B ρ x x)) k)
    fresh = subst (λ p → PathP (λ i → p i)
        (transport (sym (wkLine A ρ x x)) h) (transport (sym (wkLine B ρ x x)) k))
      (agrees (fst (slots L.vz)) (C.ren-eq L.wk e) (extend ρ x) x) (snd (slots L.vz))

  private
    synth-cong : ∀ {Γ a} {s u : G.Tel Γ} →
      (∀ {b} (v : L.Var Γ b) → G.lookup s v G.≅ G.lookup u v) →
      (n : L.Ne Γ a) → N.synth s n G.≅ N.synth u n
    synth-cong es (L.head v) = es v
    synth-cong {s = s} {u} es (f L.· n) =
      C.sub-eq (L.single (L.embed n)) (N.cod-cong (synth-cong {s = s} {u} es f))
    synth-cong {s = s} {u} es (L.firstN n) = N.left-cong (synth-cong {s = s} {u} es n)
    synth-cong {s = s} {u} es (L.secondN n) =
      C.sub-eq (L.single (L.firstT (L.embedNe n))) (N.right-cong (synth-cong {s = s} {u} es n))

  -- The principal family follows the neutral head through all applications
  -- and projections, even when the two source derivations use distinct labels.
  principal : ∀ {Γ a} {s u : G.Tel Γ} {ρ : Env Γ} {η : WEnv s ρ} {ξ : WEnv u ρ}
    {A B : G.Ty Γ a} (n : L.Ne Γ a) → Slots s u ρ η ξ →
    G.Has s A (L.embedNe n) → G.Has u B (L.embedNe n) → A G.≅ B
  principal {s = s} {u} n slots h k =
    C.eq-trans (C.eq-sym (N.principal n h))
      (C.eq-trans (synth-cong {s = s} {u} (λ v → fst (slots v)) n) (N.principal n k))
