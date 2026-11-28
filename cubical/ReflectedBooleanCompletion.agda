{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedBooleanCompletion where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Empty.Base using (⊥)
import ReflectedCalculus
import ReflectedPullObstruction

module Completion {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge
  open S
  module O = ReflectedPullObstruction.Obstruction Atom Edge

  -- A trail is a finite string of actual syntax substitutions. Its index
  -- is the function on old types computed by that string, in execution order.
  data Trail : ∀ {Δ Ω} → (Ty Δ → Ty Ω) → Type ℓ where
    here : ∀ {Γ} → Trail (λ (a : Ty Γ) → a)
    pre : ∀ {Γ Δ Ω} {f : Ty Δ → Ty Ω} (σ : Sub Δ Γ) → Trail f →
          Trail (λ a → f (pull a σ))

  post : ∀ {Γ Δ Ω} {f : Ty Γ → Ty Δ} → Trail f → (τ : Sub Ω Δ) →
         Trail (λ a → pull (f a) τ)
  post here τ = pre τ here
  post (pre σ w) τ = pre σ (post w τ)

  -- The two ways round the square are substitution first at σ then τ,
  -- or type composition followed by the single composite. All four sides
  -- can sit beneath any trail. No truncation of the old types is assumed.
  data Completed (Ω : Con) : Type ℓ where
    old : Ty Ω → Completed Ω
    stable : ∀ {Γ Δ} {f : Ty Δ → Ty Ω} (w : Trail f) (σ : Sub Δ Γ) →
      old (f (pull (bool Γ) σ)) ≡ old (f (bool Δ))
    unit-cell : ∀ {Γ} {f : Ty Γ → Ty Ω} (w : Trail f) →
      stable w ident ≡ cong (λ a → old (f a)) (ty-id (bool Γ))
    comp-cell : ∀ {Γ Δ Θ} {f : Ty Θ → Ty Ω} (w : Trail f)
      (σ : Sub Δ Γ) (τ : Sub Θ Δ) → Square
        (stable (pre τ w) σ) (stable w (comp σ τ))
        (cong (λ a → old (f a)) (ty-comp (bool Γ) σ τ)) (stable w τ)

  reindex : ∀ {Δ Ω} → Sub Ω Δ → Completed Δ → Completed Ω
  reindex τ (old a) = old (pull a τ)
  reindex τ (stable w σ i) = stable (post w τ) σ i
  reindex τ (unit-cell w i j) = unit-cell (post w τ) i j
  reindex τ (comp-cell w σ υ i j) = comp-cell (post w τ) σ υ i j

  bool-pull : ∀ {Γ Δ} (σ : Sub Δ Γ) → reindex σ (old (bool Γ)) ≡ old (bool Δ)
  bool-pull σ = stable here σ

  bool-composition : ∀ {Γ Δ Θ} (σ : Sub Δ Γ) (τ : Sub Θ Δ) → Square
    (cong (reindex τ) (bool-pull σ)) (bool-pull (comp σ τ))
    (cong old (ty-comp (bool Γ) σ τ)) (bool-pull τ)
  bool-composition σ τ = comp-cell here σ τ

  record Diagram {m : Level} (Ω : Con) (X : Type m) : Type (ℓ-max ℓ m) where
    field
      point : Ty Ω → X
      edge : ∀ {Γ Δ} {f : Ty Δ → Ty Ω} (w : Trail f) (σ : Sub Δ Γ) →
        point (f (pull (bool Γ) σ)) ≡ point (f (bool Δ))
      unit : ∀ {Γ} {f : Ty Γ → Ty Ω} (w : Trail f) →
        edge w ident ≡ cong (λ a → point (f a)) (ty-id (bool Γ))
      compose : ∀ {Γ Δ Θ} {f : Ty Θ → Ty Ω} (w : Trail f)
        (σ : Sub Δ Γ) (τ : Sub Θ Δ) → Square
          (edge (pre τ w) σ) (edge w (comp σ τ))
          (cong (λ a → point (f a)) (ty-comp (bool Γ) σ τ)) (edge w τ)

  restrict : ∀ {m Ω} {X : Type m} → (Completed Ω → X) → Diagram Ω X
  Diagram.point (restrict h) a = h (old a)
  Diagram.edge (restrict h) w σ i = h (stable w σ i)
  Diagram.unit (restrict h) w i j = h (unit-cell w i j)
  Diagram.compose (restrict h) w σ τ i j = h (comp-cell w σ τ i j)

  realize : ∀ {m Ω} {X : Type m} → Diagram Ω X → Completed Ω → X
  realize d (old a) = Diagram.point d a
  realize d (stable w σ i) = Diagram.edge d w σ i
  realize d (unit-cell w i j) = Diagram.unit d w i j
  realize d (comp-cell w σ τ i j) = Diagram.compose d w σ τ i j

  realize-restrict : ∀ {m Ω} {X : Type m} (h : Completed Ω → X) →
                     (a : Completed Ω) → realize (restrict h) a ≡ h a
  realize-restrict h (old a) = refl
  realize-restrict h (stable w σ i) = refl
  realize-restrict h (unit-cell w i j) = refl
  realize-restrict h (comp-cell w σ τ i j) = refl

  mapping-property : ∀ {m Ω} {X : Type m} → (Completed Ω → X) ≃ Diagram Ω X
  mapping-property = isoToEquiv (iso restrict realize (λ _ → refl)
                                             (λ h → funExt (realize-restrict h)))

  -- The same classification over a *specified* interpretation. Its path
  -- of agreement on old types is part of the data on both sides.
  extensions-of : ∀ {m Ω} {X : Type m} (h : Ty Ω → X) →
      (Σ[ k ∈ (Completed Ω → X) ] ((λ a → k (old a)) ≡ h))
      ≃ (Σ[ d ∈ Diagram Ω X ] (Diagram.point d ≡ h))
  extensions-of h = isoToEquiv (iso
    (λ { (k , e) → restrict k , e })
    (λ { (d , e) → realize d , e })
    (λ _ → refl)
    (λ { (k , e) i → (λ a → realize-restrict k a i) , e }))

  -- A dependent carrier of guards can have nontrivial transport.
  -- Identity and composition compare that actual transport on payloads.
  module Guards {m : Level} {Ω : Con} (G : Completed Ω → Type m) where
    carry : ∀ {Γ} (σ : Sub Ω Γ) → G (old (pull (bool Γ) σ)) → G (old (bool Ω))
    carry σ = subst G (bool-pull σ)

    carry-id : (u : G (old (pull (bool Ω) ident))) →
      carry ident u ≡ subst G (cong old (ty-id (bool Ω))) u
    carry-id u i = subst G (unit-cell here i) u

    carry-comp : ∀ {Γ Δ} (σ : Sub Δ Γ) (τ : Sub Ω Δ)
      (u : G (old (pull (pull (bool Γ) σ) τ))) →
      carry τ (subst G (cong (reindex τ) (bool-pull σ)) u) ≡
      carry (comp σ τ) (subst G (cong old (ty-comp (bool Γ) σ τ)) u)
    carry-comp {Γ} σ τ u =
      sym (substComposite G (cong (reindex τ) (bool-pull σ)) (bool-pull τ) u)
      ∙ cong (λ e → subst G e u) (sym (Square→compPath (bool-composition σ τ)))
      ∙ substComposite G (cong old (ty-comp (bool Γ) σ τ)) (bool-pull (comp σ τ)) u

  no-retraction : ∀ {Γ} (a : Ty Γ) (r : Completed (Γ ▻ a) → Ty (Γ ▻ a)) →
    ((t : Ty (Γ ▻ a)) → r (old t) ≡ t) → ⊥
  no-retraction a r section =
    O.weakening-changes-bool a (sym (section _) ∙ cong r (bool-pull drop) ∙ section _)

  module Standard {m : Level} (X : Type m) (F : X → Type m) (policy : X → X → X)
    (atom-map : Atom → X) (edge-map : ∀ a b → Edge a b → atom-map a ≡ atom-map b) where
    module M = Model X F policy atom-map edge-map

    -- Evaluate a trail at an environment. This comparison is natural in
    -- its old type argument, also when that argument runs along a path.
    via : ∀ {Γ Ω} {f : Ty Γ → Ty Ω} → Trail f → M.Env Ω → M.Env Γ
    via here δ = δ
    via (pre σ w) δ = M.env σ (via w δ)

    compare : ∀ {Γ Ω} {f : Ty Γ → Ty Ω} (w : Trail f) (a : Ty Γ) (δ : M.Env Ω) →
              M.El (f a) δ ≡ M.El a (via w δ)
    compare here a δ = refl
    compare (pre σ w) a δ = compare w (pull a σ) δ

    private
      Bit = Lift {j = m} Bool
      Based = singl Bit

      -- Keep the actual path back to the one Boolean interpretation.
      -- Its singleton is contractible even though the universe is not a set.
      tip : ∀ {Γ Ω} {f : Ty Γ → Ty Ω} (w : Trail f) (a : Ty Γ) (δ : M.Env Ω) →
            Bit ≡ M.El a (via w δ) → Based
      tip {f = f} w a δ p = M.El (f a) δ , p ∙ sym (compare w a δ)

      connect : (u v : Based) → u ≡ v
      connect = isPropSingl

      fill-based : {u v u′ v′ : Based} (l : u ≡ v) (r : u′ ≡ v′) (t : u ≡ u′) (b : v ≡ v′) →
             Square l r t b
      fill-based l r t b = isProp→PathP (λ i → isProp→isSet connect (t i) (b i)) l r

      line : ∀ {Γ Δ Ω} {f : Ty Δ → Ty Ω} (w : Trail f) (σ : Sub Δ Γ) (δ : M.Env Ω) →
          tip w (pull (bool Γ) σ) δ refl ≡ tip w (bool Δ) δ refl
      line w σ δ = connect _ _

    ground : ∀ {Ω} (δ : M.Env Ω) → Diagram Ω (Type m)
    Diagram.point (ground δ) a = M.El a δ
    Diagram.edge (ground δ) w σ i = fst (line w σ δ i)
    Diagram.unit (ground δ) {Γ} w i j = fst
      (isProp→isSet connect _ _ (line w ident δ) (λ k → tip w (ty-id (bool Γ) k) δ refl) i j)
    Diagram.compose (ground δ) {Γ} w σ τ i j = fst
      (fill-based (line (pre τ w) σ δ) (line w (comp σ τ) δ)
        (λ k → tip w (ty-comp (bool Γ) σ τ k) δ refl) (line w τ δ) i j)

    interpret : ∀ {Ω} → Completed Ω → M.Env Ω → Type m
    interpret a δ = realize (ground δ) a

    interpret-old : ∀ {Ω} (a : Ty Ω) (δ : M.Env Ω) → interpret (old a) δ ≡ M.El a δ
    interpret-old a δ = refl

    -- At a Boolean guard in a standard ground, the chosen stability edge
    -- is the identity in the universe. In particular it cannot flip the bit.
    ground-bool-path : ∀ {Γ Δ} (σ : Sub Δ Γ) (δ : M.Env Δ) →
      cong (λ a → interpret a δ) (bool-pull σ) ≡ refl
    ground-bool-path σ δ i j =
      fst (isProp→isSet connect _ _ (line here σ δ) refl i j)

    ground-carry : ∀ {Γ Δ} (σ : Sub Δ Γ) (δ : M.Env Δ) (b : Lift {j = m} Bool) →
      Guards.carry (λ a → interpret a δ) σ b ≡ b
    ground-carry σ δ b = cong (λ p → transport p b) (ground-bool-path σ δ) ∙ transportRefl b
