{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockPresentationHigher where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; invEq; secEq; _∙ₑ_; fiber; equivΠCod; equiv-proof)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.Homotopy.EilenbergMacLane.Base as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as K
import Cubical.HITs.GroupoidTruncation as Tr
import ResidentClockPresentation as Clock

-- What does attaching a named assertion idle = idle actually do? Give
-- it an independent name for each member of R. The old archive has no
-- commands and hence only one cut, with an arbitrary pinned reply.
module Redundant {r} (R : Type r) where
  module G = Clock.Graph Unit (λ _ _ → ⊥)
  module F = G.Free
  module L = G.Laws R (λ _ → G.equate tt tt G.idle G.idle)

  private
    here = F.node tt

    center-old : (x : F.Clock) → here ≡ x
    center-old (F.node tt) = refl
    center-old (F.edge x y () i)

    center-new : (z : L.Presented) → L.project here ≡ z
    center-new = Tr.elim (λ z → isSet→isGroupoid (Tr.squash₃ _ z))
      (D.install ((λ x → cong L.project (center-old x)) , λ j →
        isSet→SquareP (λ i k → Tr.squash₃ _ _) _ _ _ _))
      where module D = L.Raw (λ z → L.project here ≡ Tr.∣ z ∣₃)

  module Pinned {a} {A : Type a} (point : A) where
    module Raw = L.Raw (λ _ → A)
    module Pin = Raw.Receipt (λ f → f here ≡ point)
    old : Σ Raw.Before (λ f → f here ≡ point)
    old = (λ _ → point) , refl

    RawExtension = fiber Pin.keep-receipt old

    squares : RawExtension ≃ ((r : R) → Path (point ≡ point) refl refl)
    squares = Pin.classify old

    -- Collapsing higher cells in this source contracts the redundant
    -- presentation. This is an equivalence *before* imposing any
    -- truncation on the target response type.
    private
      reindex : (L.Presented → A) ≃ Raw.Before
      reindex = isoToEquiv (iso (λ f x → f (L.project x)) (λ g _ → g here)
        (λ g → funExt λ x → cong g (center-old x))
        (λ f → funExt λ z → cong f (center-new z)))

      reindex-pinned = Σ-cong-equiv-fst {B = λ f → f here ≡ point} reindex

    QuotientExtension = fiber (fst reindex-pinned) old

    quotient-unique : isContr QuotientExtension
    quotient-unique = snd reindex-pinned .equiv-proof old

    forget-truncation : QuotientExtension → RawExtension
    forget-truncation ((f , pin) , agrees) = ((λ z → f Tr.∣ z ∣₃) , pin) , agrees

    factored-squares-agree : (x y : QuotientExtension) →
      fst squares (forget-truncation x) ≡ fst squares (forget-truncation y)
    factored-squares-agree x y = cong (λ e → fst squares (forget-truncation e))
      (isContr→isProp quotient-unique x y)

  -- In K(A,2), a raw square retains exactly one element of the abelian
  -- group A. Independent relation names give a whole function R → A.
  module Degree {a} (A : AbGroup a) where
    module P = Pinned (EM.0ₖ {G = A} 2)
    classified : P.RawExtension ≃ (R → fst A)
    classified = P.squares ∙ₑ equivΠCod (λ _ →
      pathToEquiv (λ i → fst (Ω (K.EM≃ΩEM+1∙ {G = A} 1 (~ i))))
      ∙ₑ invEquiv (K.EM≃ΩEM+1 {G = A} 0))
