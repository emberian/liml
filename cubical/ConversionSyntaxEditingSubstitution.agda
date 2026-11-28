{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (tt*)
open import ConversionSyntaxEditing using (Script)
import ConversionSyntaxEditing

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  module M = E.M
  open E using (Doc; Fill; Image; hole; end; fork; ask; cut; reclose)
  open M using (Con; Body; Sub; inst; liftSub; specialiseBody; denote; extend; evidence)

  -- The script is preserved. Only source terms and the open holes change
  -- scope. Under a request both the route and the continuation see the
  -- additional ticket at the reindexed key.
  restrictDoc : ∀ {G D Γ} {Δ : Con D} {x A s} {f : D → G} →
    Doc Γ x A s → Sub D G f → Doc Δ (λ h → x (f h)) A s
  restrictDoc hole σ = hole
  restrictDoc (end t) σ = end (inst t σ)
  restrictDoc (fork b l r) σ = fork (inst b σ) (restrictDoc l σ) (restrictDoc r σ)
  restrictDoc (ask q w y d) σ =
    ask (inst q σ) (inst w σ) (inst y (liftSub σ)) (restrictDoc d (liftSub σ))

  restrictFill : ∀ {G D Γ} {Δ : Con D} {x A s} {f : D → G}
    (d : Doc Γ x A s) (σ : Sub D G f) → Fill d → Fill (restrictDoc {Δ = Δ} d σ)
  restrictFill hole σ b = specialiseBody b σ
  restrictFill (end t) σ u = tt*
  restrictFill {Δ = Δ} (fork b l r) σ (u , v) =
    restrictFill {Δ = Δ} l σ u , restrictFill {Δ = Δ} r σ v
  restrictFill {Δ = Δ} (ask q w y d) σ u =
    restrictFill {Δ = extend Δ (evidence (inst q σ))} d (liftSub σ) u

  restrict : ∀ {G D Γ} {Δ : Con D} {x A s} {f : D → G} →
    Image Γ x A s → Sub D G f → Image Δ (λ h → x (f h)) A s
  restrict {Δ = Δ} (d , u) σ = restrictDoc d σ , restrictFill {Δ = Δ} d σ u

  reclose-restrict : ∀ {G D Γ} {Δ : Con D} {x A s} {f : D → G}
    (d : Doc Γ x A s) (σ : Sub D G f) (u : Fill d) →
    reclose (restrictDoc {Δ = Δ} d σ) (restrictFill {Δ = Δ} d σ u) ≡
    specialiseBody (reclose d u) σ
  reclose-restrict hole σ b = refl
  reclose-restrict (end t) σ u = refl
  reclose-restrict {Δ = Δ} (fork b l r) σ (u , v) = cong (M.choose (inst b σ))
    (funExt λ { true → reclose-restrict {Δ = Δ} l σ u ; false → reclose-restrict {Δ = Δ} r σ v })
  reclose-restrict {Δ = Δ} (ask q w y d) σ u = cong (M.demand (inst q σ) (inst w σ) (inst y (liftSub σ)))
    (reclose-restrict {Δ = extend Δ (evidence (inst q σ))} d (liftSub σ) u)

  cut-specialise : ∀ {G D Γ} {Δ : Con D} {x A} {f : D → G}
    (s : Script) (b : Body Γ x A) (σ : Sub D G f) →
    cut s (specialiseBody {Δ = Δ} b σ) ≡ restrict {Δ = Δ} (cut s b) σ
  cut-specialise {Δ = Δ} s b σ =
    cong (cut s) (sym (reclose-restrict {Δ = Δ} d σ u
                       ∙ cong (λ c → specialiseBody {Δ = Δ} c σ) (E.reclose-cut s b)))
    ∙ E.cut-reclose (restrictDoc {Δ = Δ} d σ) (restrictFill {Δ = Δ} d σ u)
    where
    d = fst (cut s b)
    u = snd (cut s b)

  -- Evaluating an edited, rebased image therefore recovers its behavior
  -- in the old environment selected by the actual source substitution.
  execute : ∀ {G Γ x A s} → Image Γ x A s → (g : G) → M.P.Program A (x g)
  execute (d , u) = denote (reclose d u)

  execute-restrict : ∀ {G D Γ} {Δ : Con D} {x A s} {f : D → G}
    (z : Image Γ x A s) (σ : Sub D G f) (h : D) →
    execute (restrict {Δ = Δ} z σ) h ≡ execute z (f h)
  execute-restrict {Δ = Δ} (d , u) σ h =
    cong (λ b → denote b h) (reclose-restrict {Δ = Δ} d σ u)
    ∙ M.specialise-sound {Δ = Δ} (reclose d u) σ h

  -- Successive rebases keep the two authored substitutions visible in
  -- the terms. Executing them agrees with their single source composite.
  execute-composition : ∀ {G D C Γ} {Δ : Con D} {Θ : Con C} {x A s} {f : D → G} {k : C → D}
    (z : Image Γ x A s) (σ : Sub D G f) (τ : Sub C D k) (c : C) →
    execute (restrict {Δ = Θ} (restrict {Δ = Δ} z σ) τ) c ≡
    execute (restrict {Δ = Θ} z (M.after σ τ)) c
  execute-composition {Δ = Δ} {Θ = Θ} {k = k} z σ τ c =
    execute-restrict {Δ = Θ} (restrict {Δ = Δ} z σ) τ c ∙ execute-restrict {Δ = Δ} z σ (k c)
    ∙ sym (execute-restrict {Δ = Θ} z (M.after σ τ) c)
