{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.HITs.S1.Base as Circle
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁)
import ReplyExperimentChartCover as Cover
import ReplyExperimentChartPushout as Push
import ReplyExperimentChartSyntax as Syntax
import ReplyExperimentChartPlays as Plays
open import ReplyUniverse using (Words; registers)
open import ReplyUniverseTyping using (Formed)
import ReplyUniverseCut as Cut
import ReplyUniverseProjection as Projection
import ReplyExperimentChartExample as Example

-- An atlas may contain two separately named experiments with the same
-- coordinate action. Their samples retain those names above the target.
data ChartName : Type where
  left-site right-site left-copy : ChartName

Site = ChartName × Syntax.Values 2

coordinates : Site → Syntax.Values 2
coordinates (left-site , u) = Syntax.act Syntax.left u
coordinates (right-site , u) = Syntax.act Syntax.right u
coordinates (left-copy , u) = Syntax.act Syntax.left u

covers : (v : Syntax.Values 2) → ∥ fiber coordinates v ∥₁
covers v with Cover.syntax-cover v
... | inl (u , p) = ∣ (left-site , u) , p ∣₁
... | inr (u , p) = ∣ (right-site , u) , p ∣₁

compare-sites : ChartName → ChartName → Circle.ΩS¹
compare-sites left-site left-copy = Circle.intLoop (pos 1)
compare-sites left-copy left-site = sym (Circle.intLoop (pos 1))
compare-sites _ _ = refl

private
  same : (a : ChartName) → compare-sites a a ≡ refl
  same left-site = refl
  same right-site = refl
  same left-copy = refl

  inverse : (a b : ChartName) → compare-sites a b ≡ sym (compare-sites b a)
  inverse left-site left-site = refl
  inverse left-site right-site = refl
  inverse left-site left-copy = refl
  inverse right-site left-site = refl
  inverse right-site right-site = refl
  inverse right-site left-copy = refl
  inverse left-copy left-site = refl
  inverse left-copy right-site = refl
  inverse left-copy left-copy = refl

module At {e} (Facts : ℕ → ℕ → ℕ → Type e) {Γ p} (d : Formed Γ p) (vs : Words)
          (env : Cut.At.C.Env Facts Γ (registers vs)) (past : Words) where
  module E = Plays.At Facts d vs env past using (Future; receipt; module Atlas)
  module Atlas = E.Atlas coordinates covers using (Target; Sample; image; module Glue)
  module Glue = Atlas.Glue.For (λ _ → Circle.S¹) using (Section; Local; restrict; arrive; glue-groupoid)

  -- A witness contains the register prefix, reached play, remaining
  -- suffix, and the proof that this play emits the recorded fields.
  module Reached (u : E.Future (Plays.words (Syntax.pair 47 47))) where
    target : Atlas.Target
    target = Syntax.pair 47 47 , u
    Origin = fiber Atlas.image target

    first second third : Origin
    first  = ((left-site  , Syntax.pair 47 0) , u) , refl
    second = ((right-site , Syntax.pair 0 47) , u) , refl
    third  = ((left-copy  , Syntax.pair 47 0) , u) , refl

    keeps-receipt : (o : Origin) → E.receipt (snd (fst o)) ≡ E.receipt u
    keeps-receipt o = cong (λ z → E.receipt (snd z)) (snd o)

    name : Origin → ChartName
    name o = fst (fst (fst o))

    value : Origin → Circle.S¹
    value _ = Circle.base

    links : 2-Constant value
    links x y = compare-sites (name x) (name y)

    identity : (o : Origin) → links o o ≡ refl
    identity o = same (name o)

    symmetry : (o v : Origin) → links o v ≡ sym (links v o)
    symmetry o v = inverse (name o) (name v)

    -- The other two legs and the repeated-vertex edge are reflexive.
    -- A triangle would therefore identify the zero and one windings.
    no-coherence : (c : 3-Constant value) → 3-Constant.link c ≡ links → ⊥
    no-coherence c q = 0≢1-ℤ
      (sym (Circle.windingℤLoop (pos 0)) ∙ cong Circle.winding forbidden ∙ Circle.windingℤLoop (pos 1))
      where
      Triangle : 2-Constant value → Type
      Triangle k = Square (k first second) (k first third) refl (k second third)
      forbidden : refl ≡ Circle.intLoop (pos 1)
      forbidden = subst Triangle q (3-Constant.coh₁ c first second third)

    local : Glue.Local
    local _ = Circle.base

    -- The constant assignment already has a global section. What fails
    -- is to obtain the prescribed comparison paths from such a section.
    constant-gluing : fiber Glue.restrict local
    constant-gluing = (λ _ → Circle.base) , refl

    arrivals : Glue.arrive local target ≡ value
    arrivals = funExt λ o → transportRefl Circle.base

    coherence-of : fiber Glue.restrict local → 3-Constant value
    coherence-of g = subst 3-Constant arrivals
      (Glue.glue-groupoid (λ _ → isGroupoidS¹) local .fst g target)

    induced : fiber Glue.restrict local → 2-Constant value
    induced g = 3-Constant.link (coherence-of g)

    no-gluing-with-links : (g : fiber Glue.restrict local) → induced g ≡ links → ⊥
    no-gluing-with-links g = no-coherence (coherence-of g)


-- This receipt is the completed instrument run that consumes 47, admits
-- the ticket 47 in ground 13 at key 50, and has an empty remaining suffix.
module Diagonal = At.Reached Example.Facts Projection.formation Projection.Swap.row Example.env [] Example.diagFuture

origin-fields : (o : Diagonal.Origin) → Example.E.fields (Example.E.receipt (snd (fst o))) ≡ 47 ∷ 47 ∷ []
origin-fields o = cong Example.E.fields (Diagonal.keeps-receipt o)

-- Fiber of restriction to the pair of local forecasts. An element keeps
-- the global forecast together with its specified identification with
-- each local forecast. Both identifications are part of a relative gluing.
module FixedLocals {ℓ} (P : Cover.Point → Type ℓ) where
  private module D = Push.Sections P

  Locals = ((x : Cover.Point) → P (Cover.L x)) × ((x : Cover.Point) → P (Cover.R x))

  Seams : Locals → Type ℓ
  Seams (l , r) = (n : ℕ) → PathP (λ i → P (Push.seamPath n i))
    (l (Push.leftBoundary n)) (r (Push.rightBoundary n))

  restrictions : D.Global → Locals
  restrictions f = (λ x → f (Cover.L x)) , (λ x → f (Cover.R x))

  abstract
    relative : (lr : Locals) → fiber restrictions lr ≃ Seams lr
    relative lr = Σ-cong-equiv-fst {B = λ z → fst z ≡ lr} paired
      ∙ₑ invEquiv (fiberProjEquiv Locals Seams lr)
      where
      paired : D.Global ≃ Σ Locals Seams
      paired = D.descent ∙ₑ isoToEquiv (iso
        (λ { (l , r , h) → (l , r) , h }) (λ { ((l , r) , h) → l , r , h })
        (λ { ((l , r) , h) → refl }) (λ { (l , r , h) → refl }))

module ReceiptSeams where
  Forecast : Cover.Point → Type
  Forecast x = Example.FutureAt x → Circle.S¹
  private module F = FixedLocals Forecast

  local-forecasts : F.Locals
  local-forecasts = (λ _ _ → Circle.base) , (λ _ _ → Circle.base)

  RelativeGluing = fiber F.restrictions local-forecasts
  Seam = F.Seams local-forecasts

  classify : RelativeGluing ≃ Seam
  classify = F.relative local-forecasts

  -- The signed loop occurs only at the diagonal coordinate 47.
  private
    at-47 : ℤ → ℕ → Circle.ΩS¹
    at-47 k n with discreteℕ n 47
    ... | yes _ = Circle.intLoop k
    ... | no _ = refl

  wire : ℤ → Seam
  wire k n i u = at-47 k n i

  elsewhere : (k : ℤ) (n : ℕ) → (n ≡ 47 → ⊥) → wire k n ≡ (λ _ _ → Circle.base)
  elsewhere k n different with discreteℕ n 47
  ... | yes p = rec (different p)
  ... | no _ = refl

  -- At this closed coordinate the arithmetic path computes pointwise.
  -- Evaluate at precisely the admitted receipt throughout the whole seam.
  read : Seam → Circle.ΩS¹
  read h i = h 47 i Example.diagFuture

  glued : ℤ → RelativeGluing
  glued k = invEq classify (wire k)

  winding : RelativeGluing → ℤ
  winding g = Circle.winding (read (classify .fst g))

  reads-winding : (k : ℤ) → winding (glued k) ≡ k
  reads-winding k = cong (λ h → Circle.winding (read h)) (secEq classify (wire k))
                  ∙ Circle.windingℤLoop k

  distinguish : ∀ {j k} → glued j ≡ glued k → j ≡ k
  distinguish {j} {k} p = sym (reads-winding j) ∙ cong winding p ∙ reads-winding k

  zero≠one : glued (pos 0) ≡ glued (pos 1) → ⊥
  zero≠one p = 0≢1-ℤ (distinguish {pos 0} {pos 1} p)
