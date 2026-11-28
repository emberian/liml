{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; invEq; secEq; retEq; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrRetract; isOfHLevelPath)
open import Cubical.Data.Unit.Properties using (isContr→Iso2)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Bool.Base using (true; false; _and_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; fiberProjEquiv; Σ-contractSnd)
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
import ReplyUniverseGrowth as G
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

-- For fixed constant local forecasts, every reachable diagonal execution
-- can observe a based loop. The function space enforces naturality in
-- paths of executions, even when the ground evidence has higher identity.
module OverlapReads {u v} (U : Cover.Point → Type u) {V : Type v} (base : V) where
  private module F = FixedLocals (λ x → U x → V)
  local-pair : F.Locals
  local-pair = (λ _ _ → base) , λ _ _ → base
  Relative = fiber F.restrictions local-pair
  DiagonalExecutions = Σ[ n ∈ ℕ ] U (n , n)

  private
    read-path : ∀ {x y} (q : x ≡ y) →
      PathP (λ i → U (q i) → V) (λ _ → base) (λ _ → base) ≃ (U y → base ≡ base)
    read-path {x} = J (λ y q → PathP (λ i → U (q i) → V) (λ _ → base) (λ _ → base) ≃ (U y → base ≡ base))
      (isoToEquiv (iso (λ p u i → p i u) (λ f i u → f u i) (λ _ → refl) (λ _ → refl)))

  abstract
    classify : Relative ≃ (DiagonalExecutions → base ≡ base)
    classify = F.relative local-pair ∙ₑ equivΠCod (λ n → read-path (Push.seamPath n))
      ∙ₑ isoToEquiv (iso (λ h z → h (fst z) (snd z)) (λ k x u → k (x , u)) (λ _ → refl) (λ _ → refl))

  vacant : (DiagonalExecutions → ⊥) → isContr Relative
  vacant void = isContrRetract (classify .fst) (invEq classify) (retEq classify)
    ((λ z → rec (void z)) , λ f → funExt λ z → rec (void z))

  one : isContr DiagonalExecutions → Relative ≃ (base ≡ base)
  one center = classify ∙ₑ isoToEquiv (isContr→Iso2 center)

module Before = OverlapReads (λ x → Example.Prior.Future (Plays.words (Cover.encode x))) Circle.base
module After = OverlapReads Example.FutureAt Circle.base

before-contractible : isContr Before.Relative
before-contractible = Before.vacant (λ { (n , u) → Example.prior-no-overlap n u })

after-integers : After.Relative ≃ ℤ
after-integers = After.one Example.diagonal-center ∙ₑ isoToEquiv Circle.ΩS¹Isoℤ

-- This restriction follows the actual growth map on completed plays.
-- Evaluating on a promoted play pulls the receiving seam back to the old
-- cut. The prior relative section also specifies both local readbacks.
module Change {u u′ v} {U : Cover.Point → Type u} {U′ : Cover.Point → Type u′}
  {V : Type v} (base : V) (carry : (x : Cover.Point) → U x → U′ x) where
  private
    module O = OverlapReads U base
    module N = OverlapReads U′ base

  map-diagonal : O.DiagonalExecutions → N.DiagonalExecutions
  map-diagonal (n , h) = n , carry (n , n) h

  read-old : N.Relative → O.Relative
  read-old g = invEq O.classify (λ z → N.classify .fst g (map-diagonal z))

  computes : (g : N.Relative) (z : O.DiagonalExecutions) →
    O.classify .fst (read-old g) z ≡ N.classify .fst g (map-diagonal z)
  computes g z = funExt⁻ (secEq O.classify _) z

private
  grant : ∀ r k v → Projection.Allowed Projection.Swap.fs r k v → Example.Facts r k v
  grant r k v h with (r == 13) and (k == 50) and (v == 47)
  ... | true = refl
  ... | false with (r == 13) and (k == 63) and (v == 1)
  ...   | true = refl
  ...   | false = h

  module Growth = G.Along grant
  module Promotion = Growth.Executions Projection.formation Projection.Swap.row Projection.swap-rows Example.env

carry-reply : (x : Cover.Point) → Example.Prior.Future (Plays.words (Cover.encode x)) → Example.FutureAt x
carry-reply x (rest , p , h) = rest , Promotion.promote p , Promotion.keep-words p ∙ h

module Recut = Change Circle.base carry-reply

-- Even after we fix the *particular* old gluing and its identification
-- with the restriction, the exact space of new choices is one integer.
new-obligation : (old : Before.Relative) → fiber Recut.read-old old ≃ ℤ
new-obligation old = Σ-contractSnd (λ g → isOfHLevelPath 0 before-contractible _ old) ∙ₑ after-integers
