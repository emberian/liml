{-# OPTIONS --cubical --safe --guardedness #-}
module ClockRelationSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; invEq; retEq; secEq; _∙ₑ_; isEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; invIso)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv; PathP≡compPath)
open import Cubical.Foundations.Pointed.Base using (_→∙_)
open import Cubical.Data.Sigma using (Σ-cong-equiv; Σ-cong-equiv-snd; Σ-cong-equiv-fst; fiberProjEquiv; Σ≡Prop; Σ≡PropEquiv; Σ-assoc-≃; _×_)
import Cubical.HITs.Delooping.Two.Base as C
import Cubical.HITs.S1 as Circle

-- Evaluation of a dependent continuation at a cut forgets its behavior
-- on the generating tick and on the equation tick · tick = identity.
module Sections {ℓ} (P : C.Bℤ₂ → Type ℓ) (groupoids : ∀ z → isGroupoid (P z)) where
  Step : (u : P C.base) → Type ℓ
  Step u = PathP (λ i → P (C.loop i)) u u

  Relation : {u : P C.base} → Step u → Type ℓ
  Relation {u} p = SquareP (λ i j → P (C.loop² i j)) p (λ _ → u) (λ _ → u) p

  Data : P C.base → Type ℓ
  Data u = Σ (Step u) Relation

  Section = (z : C.Bℤ₂) → P z

  observe : Section → Σ (P C.base) Data
  observe s = s C.base , (λ i → s (C.loop i)) , λ i j → s (C.loop² i j)

  build : Σ (P C.base) Data → Section
  build (u , p , r) = C.Elim.elim P u p r (isOfHLevel→isOfHLevelDep 3 groupoids)

  recover : (s : Section) → build (observe s) ≡ s
  recover s = funExt (C.Elim.elim (λ z → build (observe s) z ≡ s z) refl
    (λ i j → s (C.loop i)) (λ i j k → s (C.loop² i j))
    (isOfHLevel→isOfHLevelDep 3 (λ z → isSet→isGroupoid (groupoids z _ _))))

  declarations : Section ≃ Σ (P C.base) Data
  declarations = isoToEquiv (iso observe build (λ _ → refl) recover)

  Pinned : P C.base → Type ℓ
  Pinned u = fiber (λ (s : Section) → s C.base) u

  classify : (u : P C.base) → Pinned u ≃ Data u
  classify u = Σ-cong-equiv-fst {B = λ pack → fst pack ≡ u} declarations
    ∙ₑ invEquiv (fiberProjEquiv (P C.base) Data u)

  at-refl : (s : Section) → fst (classify (s C.base)) (s , refl) ≡ snd (observe s)
  at-refl s = substRefl {B = Data} (snd (observe s))

-- An authored, cut-indexed readout acts on the very same square that
-- certified the old continuation. The relative fiber classifies all
-- reconstructions of one particular downstream pinned continuation.
module Readout {ℓ ℓ'} {P : C.Bℤ₂ → Type ℓ} {Q : C.Bℤ₂ → Type ℓ'}
  (ps : ∀ z → isGroupoid (P z)) (qs : ∀ z → isGroupoid (Q z))
  (act : (z : C.Bℤ₂) → P z → Q z) where
  module S = Sections P ps
  module T = Sections Q qs

  apply : ∀ {u} → S.Pinned u → T.Pinned (act C.base u)
  apply (s , e) = (λ z → act z (s z)) , cong (act C.base) e

  cells : ∀ {u} → S.Data u → T.Data (act C.base u)
  cells (p , r) = (λ i → act (C.loop i) (p i)) , λ i j → act (C.loop² i j) (r i j)

  natural : ∀ {u} (s : S.Pinned u) →
    fst (T.classify (act C.base u)) (apply s) ≡ cells (fst (S.classify u) s)
  natural (s , e) = J (λ u e →
      fst (T.classify (act C.base u)) (apply (s , e)) ≡ cells (fst (S.classify u) (s , e)))
    (T.at-refl (λ z → act z (s z)) ∙ sym (cong cells (S.at-refl s))) e

  residual : ∀ {u} (t : T.Pinned (act C.base u)) →
    fiber (apply {u}) t ≃ fiber (cells {u}) (fst (T.classify (act C.base u)) t)
  residual {u} t = Σ-cong-equiv-snd (λ s → congEquiv (T.classify (act C.base u))
      ∙ₑ compPathlEquiv (sym (natural s)))
    ∙ₑ Σ-cong-equiv-fst {B = λ d → cells d ≡ fst (T.classify (act C.base u)) t} (S.classify u)

module Pointed {ℓ} {A : Type ℓ} (groupoid : isGroupoid A) (pt : A) where
  module S = Sections (λ _ → A) (λ _ → groupoid)

  Based = (C.Bℤ₂ , C.base) →∙ (A , pt)
  Involutions = Σ[ p ∈ (pt ≡ pt) ] (p ∙ p ≡ refl)

  relation : (p : pt ≡ pt) → Square p refl refl p ≃ (p ∙ p ≡ refl)
  relation p = pathToEquiv (PathP≡compPath p p refl)

  classify : Based ≃ Involutions
  classify = S.classify pt ∙ₑ Σ-cong-equiv-snd relation

open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as K

-- The elements are coordinates for actual loops in the delooping of G.
module Algebra {ℓ} (G : Group ℓ) where
  open GroupStr (snd G)
  pt : EM.EM₁ G
  pt = EM.embase

  module M = Pointed EM.emsquash pt
  Based = M.Based
  OrderTwo : fst G → Type ℓ
  OrderTwo g = g · g ≡ 1g

  torsion-prop : (g : fst G) → isProp (OrderTwo g)
  torsion-prop g = is-set (g · g) 1g

  Torsion = Σ (fst G) OrderTwo

  loops = isoToEquiv (invIso (K.ΩEM₁Iso G))

  square-coordinates : (g : fst G) → OrderTwo g ≃ (EM.emloop g ∙ EM.emloop g ≡ refl)
  square-coordinates g = congEquiv loops
    ∙ₑ compPathlEquiv (sym (EM.emloop-comp G g g)) ∙ₑ compPathrEquiv (EM.emloop-1g G)

  coordinates : Torsion ≃ M.Involutions
  coordinates = Σ-cong-equiv loops square-coordinates

  -- This representative computes at the basepoint and generating tick.
  realize : Torsion → Based
  realize (g , r) = C.Elim.rec pt (EM.emloop g)
    (invEq (M.relation _) (fst (square-coordinates g) r)) EM.emsquash , refl

  code-law : (t : Torsion) → fst M.classify (realize t) ≡ fst coordinates t
  code-law t = Σ≡Prop (λ p → EM.emsquash pt pt (p ∙ p) refl)
    (cong fst (M.S.at-refl (fst (realize t))))

  realization : Torsion ≃ Based
  realization = realize , subst isEquiv
    (funExt λ t → sym (cong (invEq M.classify) (code-law t)) ∙ retEq M.classify (realize t))
    (snd (coordinates ∙ₑ invEquiv M.classify))

module Projection {ℓ ℓ'} {G : Group ℓ} {H : Group ℓ'} (q : GroupHom G H) where
  module S = Algebra G
  module T = Algebra H
  open IsGroupHom (snd q)

  post : S.Based → T.Based
  post (f , p) = (λ z → K.inducedFun-EM₁ q (f z)) , cong (K.inducedFun-EM₁ q) p

  act : S.Torsion → T.Torsion
  act (g , r) = fst q g , sym (pres· g g) ∙∙ cong (fst q) r ∙∙ pres1

  -- The recursion principle for the induced map sends emloop g to
  -- emloop (q g). Groupoid truncation identifies the two proofs of its law.
  mapped-generator : (t : S.Torsion) → fst T.M.classify (post (S.realize t)) ≡ fst T.coordinates (act t)
  mapped-generator t = Σ≡Prop (λ p → EM.emsquash T.pt T.pt (p ∙ p) refl)
    (cong fst (T.M.S.at-refl (fst (post (S.realize t)))))

  GeneratorLift : fst H → Type _
  GeneratorLift h = Σ[ g ∈ fst G ] S.OrderTwo g × (fst q g ≡ h)

  -- Includes the pointed homotopy back to this particular archived map.
  -- q may have many pointwise preimages whose squares fail the relation.
  pinned-lifts : (t : T.Torsion) → fiber post (T.realize t) ≃ GeneratorLift (fst t)
  pinned-lifts t = invEquiv (Σ-cong-equiv-fst {B = λ a → post a ≡ T.realize t} S.realization)
    ∙ₑ Σ-cong-equiv-snd (λ u → congEquiv T.M.classify
       ∙ₑ compPathlEquiv (sym (mapped-generator u)) ∙ₑ compPathrEquiv (T.code-law t)
       ∙ₑ invEquiv (congEquiv T.coordinates) ∙ₑ invEquiv (Σ≡PropEquiv T.torsion-prop))
    ∙ₑ Σ-assoc-≃

  archived-lifts : (s : T.Based) → fiber post s ≃ GeneratorLift (fst (invEq T.realization s))
  archived-lifts s = Σ-cong-equiv-snd (λ u → compPathrEquiv (sym (secEq T.realization s)))
    ∙ₑ pinned-lifts (invEq T.realization s)

-- Change of clock that imposes the two-tick equation on the free tick.
impose : Circle.S¹ → C.Bℤ₂
impose Circle.base = C.base
impose (Circle.loop i) = C.loop i

module NewEquation {ℓ} (P : C.Bℤ₂ → Type ℓ) (groupoids : ∀ z → isGroupoid (P z)) where
  module S = Sections P groupoids
  Free = (z : Circle.S¹) → P (impose z)
  Archive = λ (u : P C.base) → fiber (λ (f : Free) → f Circle.base) u

  restrict : ∀ {u} → S.Pinned u → Archive u
  restrict (s , e) = (λ z → s (impose z)) , e

  record-tick : ∀ {u} → S.Step u → Archive u
  record-tick {u} p = Circle.elim (λ z → P (impose z)) u p , refl

  private
    cells : Free → Σ (P C.base) S.Step
    cells s = s Circle.base , λ i → s (Circle.loop i)

    free : Free ≃ Σ (P C.base) S.Step
    free = isoToEquiv (iso cells (λ { (u , p) → fst (record-tick p) }) (λ _ → refl)
      (λ s → funExt (Circle.elim _ refl (λ i j → s (Circle.loop i)))))

  generator : (u : P C.base) → Archive u ≃ S.Step u
  generator u = Σ-cong-equiv-fst {B = λ c → fst c ≡ u} free
    ∙ₑ invEquiv (fiberProjEquiv (P C.base) S.Step u)

  private
    natural : ∀ {u} (s : S.Pinned u) →
      fst (generator u) (restrict s) ≡ fst (fst (S.classify u) s)
    natural (s , e) = J (λ u e → fst (generator u) (restrict (s , e)) ≡ fst (fst (S.classify u) (s , e)))
      (substRefl {B = S.Step} (λ i → s (C.loop i)) ∙ sym (cong fst (S.at-refl s))) e

  -- Fix the whole old continuation, including its receipt at the saved cut.
  -- Its extension space is exactly the relation over its transported tick.
  residual : ∀ {u} (old : Archive u) → fiber (restrict {u}) old ≃ S.Relation (fst (generator u) old)
  residual {u} old = Σ-cong-equiv-snd (λ s → congEquiv (generator u) ∙ₑ compPathlEquiv (sym (natural s)))
    ∙ₑ Σ-cong-equiv-fst {B = λ d → fst d ≡ fst (generator u) old} (S.classify u)
    ∙ₑ invEquiv (fiberProjEquiv (S.Step u) S.Relation (fst (generator u) old))

  residual-for-tick : ∀ {u} (p : S.Step u) → fiber restrict (record-tick p) ≃ S.Relation p
  residual-for-tick p = residual (record-tick p) ∙ₑ pathToEquiv (cong S.Relation (substRefl {B = S.Step} p))

  -- At groupoid-valued replies the remaining equation is a proposition.
  -- When it is inhabited the extension, including its restriction receipt,
  -- is unique up to a contractible space of choices.
  unique-extension : ∀ {u} (old : Archive u) → isProp (fiber (restrict {u}) old)
  unique-extension old = isOfHLevelRespectEquiv 1 (invEquiv (residual old))
    (isOfHLevelPathP' 1 (isOfHLevelPathP' 2 (groupoids _) _ _) _ _)
