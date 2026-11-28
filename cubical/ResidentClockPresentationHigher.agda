{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockPresentationHigher where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; invEq; secEq; _∙ₑ_; fiber; equivΠCod; equiv-proof)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Pointed.Base using (Pointed)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; iso)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.Homotopy.EilenbergMacLane.Base as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as K
import Cubical.HITs.GroupoidTruncation as Tr
import ResidentClockPresentation as Clock

private
  module PointChange {a} {X Y : Pointed a} (p : X ≡ Y) where
    change : fst X ≃ fst Y
    change = pathToEquiv (cong fst p)

    stationary : fst change (snd X) ≡ snd Y
    stationary = fromPathP {A = λ i → fst (p i)} (λ i → snd (p i))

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

    stationary : QuotientExtension
    stationary = ((λ _ → point) , refl) , refl

    stationary-squares : fst squares (forget-truncation stationary) ≡ (λ _ → refl)
    stationary-squares = substRefl {B = λ (o : Σ Raw.Before (λ f → f here ≡ point)) → Raw.Guards (fst o)}
      {x = old} (λ _ → refl)

    -- A descent of this particular raw inhabitant includes a path to it
    -- after forgetting source truncation. Classify that entire fiber.
    descent : (old : RawExtension) →
      fiber forget-truncation old ≃ (forget-truncation stationary ≡ old)
    descent old = invEquiv (Σ-cong-equiv-fst {B = λ e → forget-truncation e ≡ old} unit)
      ∙ₑ isoToEquiv (iso snd (λ p → tt , p) (λ _ → refl) (λ { (tt , _) → refl }))
      where
      unit : Unit ≃ QuotientExtension
      unit = isoToEquiv (iso (λ _ → stationary) (λ _ → tt)
        (isContr→isProp quotient-unique stationary) (λ { tt → refl }))

  -- In K(A,2), a raw square retains exactly one element of the abelian
  -- group A. Independent relation names give a whole function R → A.
  module Degree {a} (A : AbGroup a) where
    module P = Pinned (EM.0ₖ {G = A} 2)
    private
      abstract
        degree-path : EM.EM∙ A 0 ≡ Ω (Ω (EM.EM∙ A 2))
        degree-path = K.EM≃ΩEM+1∙ {G = A} 0 ∙ cong Ω (K.EM≃ΩEM+1∙ {G = A} 1)
      module C = PointChange (sym degree-path)

    classified : P.RawExtension ≃ (R → fst A)
    classified = P.squares ∙ₑ equivΠCod (λ _ → C.change)

    private
      vanishes : fst classified (P.forget-truncation P.stationary) ≡ (λ _ → EM.0ₖ {G = A} 0)
      vanishes i r = (cong (fst C.change) (funExt⁻ P.stationary-squares r) ∙ C.stationary) i

    -- A raw screenshot can use its chosen filler as observable data.
    -- It descends to the truncated clock precisely when every named
    -- integer (or other abelian-group coordinate) returns to zero.
    exact-loss : (s : P.RawExtension) → fiber P.forget-truncation s ≃
      ((r : R) → EM.0ₖ {G = A} 0 ≡ fst classified s r)
    exact-loss s = P.descent s ∙ₑ congEquiv classified ∙ₑ compPathlEquiv (sym vanishes)
      ∙ₑ isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))

-- The same old pinned run can acquire two distinguishable higher
-- receipts. The square of degree zero descends through truncation;
-- a square of degree one obstructs descent.
module OneNamedLaw where
  open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
  open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
  module D = Redundant.Degree Unit ℤAbGroup

  record-degree : ℤ → D.P.RawExtension
  record-degree n = invEq D.classified (λ _ → n)

  zero-survives : fiber D.P.forget-truncation (record-degree (pos 0))
  zero-survives = invEq (D.exact-loss _) (λ r → sym (funExt⁻ (secEq D.classified (λ _ → pos 0)) r))

  one-fails : fiber D.P.forget-truncation (record-degree (pos 1)) → ⊥
  one-fails h = 0≢1-ℤ (fst (D.exact-loss _) h tt ∙ funExt⁻ (secEq D.classified (λ _ → pos 1)) tt)
