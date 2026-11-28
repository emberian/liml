{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveQuantifiersBaseChange where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv using (_≃_; fiber; idEquiv; invEquiv; _∙ₑ_; equivΠ; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv; Σ-cong-equiv-fst; Σ-cong-equiv-snd)

-- A witness retains both its origin and its comparison path at the
-- receiving cut. Predicates can return arbitrary types of evidence.
Some : ∀ {a b q} {X : Type a} {Y : Type b} → (X → Y) → (X → Type q) → Y → Type (ℓ-max a (ℓ-max b q))
Some f P y = Σ[ α ∈ fiber f y ] P (fst α)

Every : ∀ {a b q} {X : Type a} {Y : Type b} → (X → Y) → (X → Type q) → Y → Type (ℓ-max a (ℓ-max b q))
Every f P y = (α : fiber f y) → P (fst α)

module Along {a b} {X : Type a} {Y : Type b} (f : X → Y) where

  module Change {c} {Z : Type c} (g : Z → Y) where
    Square = Σ[ z ∈ Z ] fiber f (g z)
    to-source : Square → X
    to-source u = fst (snd u)
    to-context : Square → Z
    to-context = fst
    commute : (u : Square) → f (to-source u) ≡ g (to-context u)
    commute u = snd (snd u)

    -- A map out of any probe is exactly two maps and a pointwise
    -- comparison between their composites. The comparison is retained.
    cone : ∀ {d} (W : Type d) → (W → Square) ≃
      (Σ[ z ∈ (W → Z) ] Σ[ x ∈ (W → X) ] ((w : W) → f (x w) ≡ g (z w)))
    cone W = isoToEquiv (iso
      (λ k → (λ w → to-context (k w)) , (λ w → to-source (k w)) , λ w → commute (k w))
      (λ { (z , x , p) w → z w , x w , p w }) (λ _ → refl) (λ _ → refl))

    -- Moving from an old witness to the pullback uses the *same* origin
    -- and seam. A witness recorded over another z' with a path z' = z
    -- is recovered using the transport in fiberProjEquiv.
    compare : (z : Z) → fiber f (g z) ≃ fiber to-context z
    compare z = fiberProjEquiv Z (λ w → fiber f (g w)) z

    -- The postcondition may inspect the comparison path as well as the
    -- old receipt, or even the path from the stored context to z.
    some-witnesses : ∀ {q} (z : Z) (Q : fiber to-context z → Type q) →
      (Σ[ α ∈ fiber f (g z) ] Q (fst (compare z) α)) ≃ Σ (fiber to-context z) Q
    some-witnesses z Q = Σ-cong-equiv-fst {B = Q} (compare z)

    every-witness : ∀ {q} (z : Z) (Q : fiber to-context z → Type q) →
      ((α : fiber f (g z)) → Q (fst (compare z) α)) ≃ ((e : fiber to-context z) → Q e)
    every-witness z Q = equivΠ {B' = Q} (compare z) (λ _ → idEquiv _)

    some-base-change : ∀ {q} (P : X → Type q) (z : Z) →
      Some f P (g z) ≃ Some to-context (λ u → P (to-source u)) z
    some-base-change P z = some-witnesses z (λ u → P (to-source (fst u)))

    every-base-change : ∀ {q} (P : X → Type q) (z : Z) →
      Every f P (g z) ≃ Every to-context (λ u → P (to-source u)) z
    every-base-change P z = every-witness z (λ u → P (to-source (fst u)))

  -- One receiving cut may have several witnesses of V, with distinct
  -- continuations or higher identifications. Quantify at a chosen v.
  module Condition {c} (V : Y → Type c) where
    Evidence = Σ Y V
    Marked = Σ[ x ∈ X ] V (f x)
    mark : Marked → Evidence
    mark (x , u) = f x , u

    source : (y : Y) → V y → fiber f y → Marked
    source y v (x , p) = x , subst V (sym p) v

    -- This equivalence identifies the displayed projection square with
    -- the homotopy pullback even when V and Y have nontrivial paths.
    lift-witness : (y : Y) (v : V y) → fiber f y → fiber mark (y , v)
    lift-witness y v (x , p) = source y v (x , p) , λ i → p i , subst-filler V (sym p) v (~ i)

    forget : (y : Y) (v : V y) → fiber mark (y , v) → fiber f y
    forget y v ((x , u) , p) = x , cong fst p

    restore : (y : Y) (v : V y) (u : fiber mark (y , v)) → lift-witness y v (forget y v u) ≡ u
    restore y v ((x , u) , p) i = (x , fst (align i)) , λ j → fst (p j) , snd (align i) (~ j)
      where
      align = snd (isContrSinglP (λ j → V (fst (p (~ j)))) v) (u , λ j → snd (p (~ j)))

    witness : (y : Y) (v : V y) → fiber f y ≃ fiber mark (y , v)
    witness y v = isoToEquiv (iso (lift-witness y v) (forget y v) (restore y v) (λ _ → refl))

    condition-some : ∀ {q} (P : Marked → Type q) (y : Y) (v : V y) →
      Some mark P (y , v) ≃ (Σ[ α ∈ fiber f y ] P (source y v α))
    condition-some P y v = invEquiv (Σ-cong-equiv-fst {B = λ u → P (fst u)} (witness y v))

    condition-every : ∀ {q} (P : Marked → Type q) (y : Y) (v : V y) →
      Every mark P (y , v) ≃ ((α : fiber f y) → P (source y v α))
    condition-every P y v = invEquiv (equivΠ {B' = λ u → P (fst u)} (witness y v) (λ _ → idEquiv _))

    -- A receiving witness can be chosen before or after an origin is
    -- supplied. Its evidence is carried back along that origin's path.
    -- The result may depend on both the origin and that particular mark.
    collect-some : ∀ {q} (P : Marked → Type q) (y : Y) →
      Some f (λ x → Σ[ u ∈ V (f x) ] P (x , u)) y ≃ (Σ[ v ∈ V y ] Some mark P (y , v))
    collect-some P y =
      Σ-cong-equiv-snd (λ { (x , p) → invEquiv (Σ-cong-equiv-fst {B = λ u → P (x , u)}
                                         (pathToEquiv (cong V (sym p)))) })
      ∙ₑ isoToEquiv (iso (λ { (α , v , e) → v , α , e }) (λ { (v , α , e) → α , v , e })
                         (λ _ → refl) (λ _ → refl))
      ∙ₑ Σ-cong-equiv-snd (λ v → invEquiv (condition-some P y v))

    collect-every : ∀ {q} (P : Marked → Type q) (y : Y) →
      Every f (λ x → (u : V (f x)) → P (x , u)) y ≃ ((v : V y) → Every mark P (y , v))
    collect-every P y =
      equivΠCod (λ { (x , p) → invEquiv (equivΠ {B' = λ u → P (x , u)}
                     (pathToEquiv (cong V (sym p))) (λ _ → idEquiv _)) })
      ∙ₑ isoToEquiv (iso (λ f v α → f α v) (λ g α v → g v α)
                          (λ _ → refl) (λ _ → refl))
      ∙ₑ equivΠCod (λ v → invEquiv (condition-every P y v))
