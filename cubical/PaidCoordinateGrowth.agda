{-# OPTIONS --cubical --safe --guardedness #-}
module PaidCoordinateGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; propBiimpl→Equiv; fiber)
open import Cubical.Foundations.Path using (isProp→SquareP)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ3; isProp×; isOfHLevelPathP')
import Cubical.Data.Empty.Base as Empty
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to left; inr to right)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁)
import Cubical.HITs.PropositionalTruncation.Properties as Trunc
import FiberGrowth

module Cache {ℓ e} (Fact : Type ℓ) (compare : Discrete Fact) (E : Fact → Type e) where
  Receipt = Σ Fact E

  -- Reuse at a coordinate transports the stored proof along the equality
  -- returned by the key comparator. Distinct occurrences can share it.
  lookup : List Receipt → (f : Fact) → Maybe (E f)
  lookup [] f = nothing
  lookup ((k , evidence) ∷ rest) f with compare k f
  ... | yes same = just (subst E same evidence)
  ... | no _ = lookup rest f

  absent : (rs : List Receipt) (f : Fact) → (E f → Empty.⊥) → lookup rs f ≡ nothing
  absent rs f missing with lookup rs f
  ... | just proof = Empty.rec (missing proof)
  ... | nothing = refl

  private
    miss : ∀ {a} {A : Type a} (o : Maybe A) → ((Σ[ v ∈ A ] (o ≡ just v)) → Empty.⊥) → o ≡ nothing
    miss nothing _ = refl
    miss (just v) reject = Empty.rec (reject (v , refl))

    use : ∀ {a} {A : Type a} (o : Maybe A) → (o ≡ nothing → A) → A
    use nothing request = request refl
    use (just evidence) _ = evidence

  module Cover {o n b} {Old : Type o} {New : Type n} {Boundary : Type b}
    (l : Boundary → Old) (r : Boundary → New) (remote home : Pushout l r → Fact) where

    Due : Pushout l r → Type e
    Due x = E (remote x) × E (home x)

    module Growth = FiberGrowth.Growth l r Due
    open Growth using (Saved; Section; Residual; restrict; extend; growth-obligations; module Await) public

    -- At an arbitrary evidence-valued cut, the fresh assignments must
    -- follow the actual old assignments around every seam in the cover.
    module Membership (mere : (f : Fact) → isProp (E f)) (receipts : List Receipt) where
      Hit : Fact → Type (ℓ-max ℓ n)
      Hit f = ∥ Σ[ y ∈ New ] ((remote (inr y) ≡ f) ⊎ (home (inr y) ≡ f)) ∥₁

      -- A coordinate occurs once as an argument, however many new cases
      -- request it. A hit must supply payment precisely when lookup misses.
      Missing = (f : Fact) → Hit f → lookup receipts f ≡ nothing → E f

      private
        settle : Missing → Growth.Added
        settle pay y = one k (∣ y , left refl ∣₁) , one t (∣ y , right refl ∣₁)
          where
          k = remote (inr y)
          t = home (inr y)
          one : (f : Fact) → Hit f → E f
          one f h = use (lookup receipts f) (pay f h)

        charge : Growth.Added → Missing
        charge paid f hit _ = Trunc.rec (mere f) collect hit
          where
          collect : Σ[ y ∈ New ] ((remote (inr y) ≡ f) ⊎ (home (inr y) ≡ f)) → E f
          collect (y , left p) = subst E p (fst (paid y))
          collect (y , right p) = subst E p (snd (paid y))

        due-prop : (x : Pushout l r) → isProp (Due x)
        due-prop x = isProp× (mere _) (mere _)

        residual-prop : (s : Saved) → isProp (Residual s)
        residual-prop s (a , seams) (b , seams') i =
          (λ y → due-prop _ (a y) (b y) i) , λ j →
             isProp→SquareP (λ k t → due-prop (push j t)) refl (due-prop _ (a (r j)) (b (r j)))
               (seams j) (seams' j) i

        repair : (s : Saved) → Missing → Residual s
        repair s missing = fresh , λ j → fst (isOfHLevelPathP' 0 (due-prop _) (s (l j)) (fresh (r j)))
          where fresh = settle missing

      charges : (s : Saved) → Residual s ≃ Missing
      charges s = propBiimpl→Equiv (residual-prop s) (isPropΠ3 λ f _ _ → mere f)
        (λ residual → charge (fst residual)) (repair s)

      unpaid : (s : Saved) → fiber restrict s ≃ Missing
      unpaid s = growth-obligations s ∙ₑ charges s

      -- In the native table E itself is decidable. This gives exact
      -- subtraction of the image of *all* old cases, even when the
      -- old chart is infinite and its set of images is undecidable.
      module AllOld (s : Saved) (decide : (f : Fact) → Dec (E f)) where
        Before : Fact → Type (ℓ-max ℓ (ℓ-max e o))
        Before f = ∥ (Σ[ v ∈ E f ] (lookup receipts f ≡ just v)) ⊎
          (Σ[ x ∈ Old ] ((remote (inl x) ≡ f) ⊎ (home (inl x) ≡ f))) ∥₁

        before-paid : (f : Fact) → Before f → E f
        before-paid f = Trunc.rec (mere f) λ
          { (left (v , _)) → v
          ; (right (x , left p)) → subst E p (fst (s x))
          ; (right (x , right p)) → subst E p (snd (s x)) }

        Independent = (f : Fact) → Hit f → (Before f → Empty.⊥) → E f

        private
          remove-old : Missing → Independent
          remove-old pay f hit fresh = pay f hit (miss (lookup receipts f) (λ found → fresh ∣ left found ∣₁))

          restore : Independent → Missing
          restore pay f hit _ with decide f
          ... | yes available = available
          ... | no absent = pay f hit (λ old → absent (before-paid f old))

        difference : Missing ≃ Independent
        difference = propBiimpl→Equiv (isPropΠ3 λ f _ _ → mere f) (isPropΠ3 λ f _ _ → mere f)
          remove-old restore
