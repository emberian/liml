{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedPullObstruction where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Sigma.Base using (_×_; fst; snd; _,_)
open import Cubical.Data.Empty.Base using (⊥)
import ReflectedCalculus

-- A coordinate observable on the actual indexed syntax. Substitutions
-- act contravariantly on the argument of the observable. Swapping twice
-- is definitionally the identity, including for an unknown pair.
Coordinates = Bool × Bool

swap : Coordinates → Coordinates
swap s = snd s , fst s

module Obstruction {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ReflectedCalculus.Syntax Atom Edge

  action : ∀ {Γ Δ} → Sub Δ Γ → Coordinates → Coordinates
  action identᶜ s = s
  action (compᶜ σ τ) s = action σ (action τ s)
  action terminal s = swap s
  action drop s = swap s
  action drop-name s = swap s
  action (lift-name σ) s = action σ s
  action (plug q) s = swap s
  action (lift-sub σ a) s = action σ s
  action (single v) s = swap s
  action (pair-sub σ v) s = swap (action σ s)
  action (sub-idˡ σ i) s = action σ s
  action (sub-idʳ σ i) s = action σ s
  action (sub-assoc σ τ υ i) s = action σ (action τ (action υ s))

  -- Name, reply and Pi have explicit pull equations; each gets a constant
  -- observable. Bool can see the first coordinate. The same interpretation
  -- also detects missing stability equations for code, Sigma and identity.
  mark : ∀ {Γ} → Ty Γ → Coordinates → Bool
  mark (nameᶜ Γ) s = false
  mark (bool Γ) s = fst s
  mark (reply q) s = false
  mark (piT a b) s = false
  mark (sigmaT a b) s = fst s
  mark (idT a v w) s = fst s
  mark (codeT Δ a) s = fst s
  mark (pullᶜ a σ) s = mark a (action σ s)
  mark (ty-id a i) s = mark a s
  mark (ty-comp a σ τ i) s = mark a (action σ (action τ s))
  mark (pi-pull a b σ i) s = false
  mark (project-type a σ v i) s = mark a (action σ s)
  mark (reply-pull q σ i) s = false
  mark (name-pull σ i) s = false

  -- Any syntax path would force *every* observation to agree, so a
  -- specific coordinate that changes gives a negative result.
  guard-path-preserves : ∀ {Γ Δ} (σ : Sub Δ Γ) →
    pull (bool Γ) σ ≡ bool Δ → (s : Coordinates) → fst (action σ s) ≡ fst s
  guard-path-preserves σ p s = cong (λ a → mark a s) p

  weakening-changes-bool : ∀ {Γ} (a : Ty Γ) →
    pull (bool Γ) (drop {a = a}) ≡ bool (Γ ▻ a) → ⊥
  weakening-changes-bool a p = false≢true (guard-path-preserves drop p (true , false))

  single-changes-bool : ∀ {Γ} {a : Ty Γ} (v : Tm Γ a) →
    pull (bool (Γ ▻ a)) (single v) ≡ bool Γ → ⊥
  single-changes-bool v p = false≢true (guard-path-preserves (single v) p (true , false))

  no-uniform-bool-pull :
    (∀ {Γ Δ} (σ : Sub Δ Γ) → pull (bool Γ) σ ≡ bool Δ) → ⊥
  no-uniform-bool-pull all = weakening-changes-bool (bool empty) (all drop)

  -- Changing the representative of Bool cannot make it stable under
  -- all substitutions either. Identity pins down the representative,
  -- and weakening then supplies the incompatible observation.
  no-uniform-boolean-representative : ∀ {Γ} (a : Ty Γ) →
    (∀ {Δ} (σ : Sub Δ Γ) → pull a σ ≡ bool Δ) → ⊥
  no-uniform-boolean-representative {Γ} a stable =
    weakening-changes-bool (bool Γ)
      (cong (λ t → pull t (drop {a = bool Γ})) (sym (stable ident) ∙ ty-id a)
       ∙ stable drop)

  weakening-changes-code : ∀ {Γ Θ} (a : Ty Γ) (b : Ty Θ) →
    pull (codeT {Γ = Γ} Θ b) (drop {a = a}) ≡ codeT Θ b → ⊥
  weakening-changes-code a b p = false≢true (cong (λ t → mark t (true , false)) p)

  no-sigma-pull : ∀ {Γ} (a c : Ty Γ) (b : Ty (Γ ▻ a)) →
    pull (sigmaT a b) (drop {a = c}) ≡
      sigmaT (pull a drop) (pull b (up drop a)) → ⊥
  no-sigma-pull a c b p = false≢true (cong (λ t → mark t (true , false)) p)

  no-identity-pull : ∀ {Γ} (a c : Ty Γ) (v w : Tm Γ a) →
    pull (idT a v w) (drop {a = c}) ≡
      idT (pull a drop) (inst v drop) (inst w drop) → ⊥
  no-identity-pull a c v w p = false≢true (cong (λ t → mark t (true , false)) p)

  -- Every standard displayed environment model already makes Bool stable.
  -- Its pointwise calculation cannot justify a reflected type conversion.
  module Standard {m : Level} (X : Type m) (F : X → Type m) (policy : X → X → X)
    (atom-map : Atom → X) (edge-map : ∀ a b → Edge a b → atom-map a ≡ atom-map b) where
    module M = Model X F policy atom-map edge-map

    bool-pull-semantic : ∀ {Γ Δ} (σ : Sub Δ Γ) (δ : M.Env Δ) →
      M.El (pull (bool Γ) σ) δ ≡ M.El (bool Δ) δ
    bool-pull-semantic σ δ = refl

    no-guard-reflection :
      (∀ {Γ Δ} (σ : Sub Δ Γ) →
         ((δ : M.Env Δ) → M.El (pull (bool Γ) σ) δ ≡ M.El (bool Δ) δ) →
         pull (bool Γ) σ ≡ bool Δ) → ⊥
    no-guard-reflection reflect = no-uniform-bool-pull λ σ → reflect σ (bool-pull-semantic σ)
