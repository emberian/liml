{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedOpenGuardCompletion where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; rUnit)
open import Cubical.Data.Bool.Base using (Bool)
import ReflectedBooleanCompletion
import ReflectedOpenGuard

module For {ℓ} (Name : Type ℓ) (Edge : Name → Name → Type ℓ) where
  module G = ReflectedOpenGuard.For Name Edge
  module C = ReflectedBooleanCompletion.Completion Name Edge
  open C.S

  -- Whiskering the entire derivation first keeps reindexing under
  -- arbitrarily many old pull constructors visible in the type of the path.
  under : ∀ {Γ Ω a} (w : G.OverBool {Γ} a) {f : Ty Γ → Ty Ω} (s : C.Trail f) →
          C.old (f a) ≡ C.old (f (bool Γ))
  under G.here s = refl
  under (G.along w σ) s = under w (C.pre σ s) ∙ C.stable s σ

  path : ∀ {Γ a} → G.OverBool {Γ} a → C.old a ≡ C.old (bool Γ)
  path w = under w C.here

  reindex-under : ∀ {Γ Δ Ω a} (w : G.OverBool {Γ} a) {f : Ty Γ → Ty Δ}
      (s : C.Trail f) (τ : Sub Ω Δ) →
      cong (C.reindex τ) (under w s) ≡ under w (C.post s τ)
  reindex-under G.here s τ = refl
  reindex-under (G.along w σ) s τ = cong-∙ (C.reindex τ) (under w (C.pre σ s)) (C.stable s σ)
    ∙ cong (_∙ C.stable (C.post s τ) σ) (reindex-under w (C.pre σ s) τ)

  path-along : ∀ {Γ Δ a} (w : G.OverBool {Γ} a) (σ : Sub Δ Γ) →
    path (G.along w σ) ≡ cong (C.reindex σ) (path w) ∙ C.bool-pull σ
  path-along w σ = cong (_∙ C.bool-pull σ) (sym (reindex-under w C.here σ))

  module At {m} (g : G.O.Ground m) where
    module M = G.O.Sem g
    module A = G.At g
    module D = G.O.Ground g
    module K = C.Standard D.World D.Ticket D.policy D.point D.edge

    private
      Bit = Lift {j = m} Bool

    -- The semantic reading of a witness is itself a path in the universe.
    -- Its transport reads the same flag as recursively chasing substitutions.
    meaning : ∀ {Γ a} → G.OverBool {Γ} a → (γ : M.Env Γ) → M.El a γ ≡ Bit
    meaning G.here γ = refl
    meaning (G.along w σ) δ = meaning w (M.env σ δ)

    meaning-reads : ∀ {Γ a} (w : G.OverBool {Γ} a) (γ : M.Env Γ) (v : M.El a γ) →
                    lower (transport (meaning w γ) v) ≡ A.read-value w γ v
    meaning-reads G.here γ v = cong lower (transportRefl v)
    meaning-reads (G.along w σ) γ v = meaning-reads w (M.env σ γ) v

    private
      -- Record the calibration to the standard Bit separately at each
      -- type in the path. Between such calibrated points the path is unique.
      calibrated : ∀ {Γ Ω a} (w : G.OverBool {Γ} a) {f : Ty Γ → Ty Ω} (s : C.Trail f) →
                   M.Env Ω → singl Bit
      calibrated {a = a} w {f} s δ =
        M.El (f a) δ , sym (meaning w (K.via s δ)) ∙ sym (K.compare s a δ)

      step : ∀ {Γ Δ Ω} {f : Ty Δ → Ty Ω} (σ : Sub Δ Γ) (s : C.Trail f) (δ : M.Env Ω) →
             calibrated G.here (C.pre σ s) δ ≡ calibrated G.here s δ
      step σ s δ = isPropSingl _ _

      tracked : ∀ {Γ Ω a} (w : G.OverBool {Γ} a) {f : Ty Γ → Ty Ω} (s : C.Trail f)
                (δ : M.Env Ω) → calibrated w s δ ≡ calibrated G.here s δ
      tracked G.here s δ = refl
      tracked (G.along w σ) s δ = tracked w (C.pre σ s) δ ∙ step σ s δ

      tracks : ∀ {Γ Ω a} (w : G.OverBool {Γ} a) {f : Ty Γ → Ty Ω} (s : C.Trail f)
               (δ : M.Env Ω) →
               cong (λ t → K.interpret t δ) (under w s) ≡ cong fst (tracked w s δ)
      tracks G.here s δ = refl
      tracks (G.along w σ) s δ =
        cong-∙ (λ t → K.interpret t δ) (under w (C.pre σ s)) (C.stable s σ)
        ∙ cong (_∙ cong fst (step σ s δ)) (tracks w (C.pre σ s) δ)
        ∙ sym (cong-∙ fst (tracked w (C.pre σ s) δ) (step σ s δ))

      uncalibrate : ∀ {u v : singl Bit} (p : u ≡ v) → cong fst p ≡ sym (snd u) ∙ snd v
      uncalibrate {u} = J (λ v p → cong fst p ≡ sym (snd u) ∙ snd v) (sym (lCancel (snd u)))

    -- Agreement in the universe, before choosing any term or Boolean.
    path-meaning : ∀ {Γ a} (w : G.OverBool {Γ} a) (γ : M.Env Γ) →
                   cong (λ t → K.interpret t γ) (path w) ≡ meaning w γ
    path-meaning w γ =
      tracks w C.here γ ∙ uncalibrate (tracked w C.here γ)
      ∙ cong₂ _∙_ (cong sym (sym (rUnit (sym (meaning w γ))))) (sym (rUnit refl))
      ∙ sym (rUnit (meaning w γ))

    carry-reads : ∀ {Γ a} (w : G.OverBool {Γ} a) (γ : M.Env Γ) (v : M.El a γ) →
      lower (subst (λ t → K.interpret t γ) (path w) v) ≡ A.read-value w γ v
    carry-reads w γ v = cong (λ p → lower (transport p v)) (path-meaning w γ) ∙ meaning-reads w γ v

    -- Instantiate the old term in the recipient and then carry its value
    -- along the generated completed-type path at that very environment.
    completed-test : ∀ {Γ} → G.Test Γ → M.Env Γ → Bool
    completed-test (G.observe w b σ) δ =
      lower (subst (λ a → K.interpret a δ) (path (G.along w σ)) (M.val (inst b σ) δ))

    test-agreement : ∀ {Γ} (t : G.Test Γ) (δ : M.Env Γ) → completed-test t δ ≡ A.test t δ
    test-agreement (G.observe w b σ) δ = carry-reads (G.along w σ) δ (M.val (inst b σ) δ)

    completed-truth : ∀ {Γ} → G.Formula Γ → M.Env Γ → Bool
    completed-truth (G.lit b) δ = b
    completed-truth (G.atom a) δ = completed-test a δ
    completed-truth (G.if′ b t e) δ =
      G.choose (completed-truth b δ) (completed-truth t δ) (completed-truth e δ)

    formula-agreement : ∀ {Γ} (p : G.Formula Γ) (δ : M.Env Γ) →
                        completed-truth p δ ≡ A.truth p δ
    formula-agreement (G.lit b) δ = refl
    formula-agreement (G.atom t) δ = test-agreement t δ
    formula-agreement (G.if′ b t e) δ i =
      G.choose (formula-agreement b δ i) (formula-agreement t δ i) (formula-agreement e δ i)

    formula-reindexed : ∀ {Γ Δ} (p : G.Formula Γ) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      completed-truth (G.map p σ) δ ≡ completed-truth p (M.env σ δ)
    formula-reindexed p σ δ =
      formula-agreement (G.map p σ) δ ∙ A.natural p σ δ ∙ sym (formula-agreement p (M.env σ δ))
