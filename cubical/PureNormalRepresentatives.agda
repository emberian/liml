{-# OPTIONS --cubical --safe --guardedness #-}
module PureNormalRepresentatives where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Empty.Properties using (isProp⊥)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ≡PropEquiv)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as Tr
import DependentSyntax
import PureConversionForms
import PureForwardSteps
import PureSourceTermination

module Representatives {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) {G : Type ℓ} (A : G → Type ℓ) where
  open DependentSyntax.Language X F
  open PureConversionForms.Present X F using (Form; node; edge; eliminate; Methods; distinct-sites)
  module T = PureSourceTermination.At X F
  module Forward = PureForwardSteps.Forward X F

  Vertex = Σ[ u ∈ Section A ] Tm G A u

  reduction-path : ∀ {u v} {a : Tm G A u} {b : Tm G A v} → Forward.Steps a b → node a ≡ node b
  reduction-path Forward.done = refl
  reduction-path (Forward.step e f tail) = edge e f ∙ reduction-path tail

  module Image {j : Level} (Accept : Vertex → Type j) where
    Representative = Σ Vertex Accept

    include : Representative → Form A
    include r = node (snd (fst r))

    Covered : Form A → Type (ℓ-max (ℓ-suc ℓ) j)
    Covered z = ∥ Σ[ r ∈ Representative ] (include r ≡ z) ∥₁

    -- Only membership is a proposition. A path remains a path in Form,
    -- even when the two terms at its ends have several representatives.
    Carrier = Σ (Form A) Covered

    routes : (x y : Carrier) → (fst x ≡ fst y) ≃ (x ≡ y)
    routes x y = Σ≡PropEquiv (λ _ → squash₁)

    over-vertices : ∀ {k} {P : Form A → Type k} → ((z : Form A) → isProp (P z)) →
      ((t : Vertex) → P (node (snd t))) → (z : Form A) → P z
    over-vertices {P = P} prop points = eliminate methods
      where
      methods : Methods P
      Methods.point methods t = points (_ , t)
      Methods.path methods {a = a} {b = b} e h =
        isProp→PathP (λ i → prop (edge e h i)) (points (_ , a)) (points (_ , b))

    whole : ((z : Form A) → Covered z) → Carrier ≃ Form A
    whole covered = isoToEquiv
      (iso fst (λ z → z , covered z) (λ _ → refl) (λ _ → Σ≡Prop (λ _ → squash₁) refl))

    -- A resident may observe a proof-bearing dependent result, so coverage
    -- must also give descent for motives at arbitrary universe levels.
    sections : ∀ {k} (covered : (z : Form A) → Covered z) (P : Form A → Type k) →
      ((z : Form A) → P z) ≃ ((x : Carrier) → P (fst x))
    sections covered P = isoToEquiv
      (iso (λ k x → k (fst x)) (λ k z → k (z , covered z))
           (λ k → funExt (λ x → cong (λ h → k (fst x , h)) (squash₁ _ _))) (λ _ → refl))

    -- Double-negation density already suffices for stable propositions:
    -- a refutation at z refutes the observation at every representative
    -- of z. Stability turns that contradiction into the observation at z.
    stable-predicates : ∀ {k} (dense : (z : Form A) → (Covered z → ⊥) → ⊥)
      (P : Form A → Type k) (prop : (z : Form A) → isProp (P z))
      (stable : (z : Form A) → ((P z → ⊥) → ⊥) → P z) →
      ((z : Form A) → P z) ≃ ((x : Carrier) → P (fst x))
    stable-predicates dense P prop stable = isoToEquiv
      (iso (λ k x → k (fst x))
           (λ k z → stable z (λ deny → dense z (λ h → deny (k (z , h)))))
           (λ _ → funExt (λ x → prop (fst x) _ _)) (λ _ → funExt (λ z → prop z _ _)))

    -- Coverage itself is a proposition with a tautological section on the
    -- image. Lifting every proposition back would in particular lift this
    -- section. Thus mere coverage is precisely the extra hypothesis for
    -- unrestricted propositional descent, weaker than choosing a scheduler.
    covers-from-descent :
      ((P : Form A → Type (ℓ-max (ℓ-suc ℓ) j)) → ((z : Form A) → isProp (P z)) →
       ((x : Carrier) → P (fst x)) → (z : Form A) → P z) → (z : Form A) → Covered z
    covers-from-descent extend-all = extend-all Covered (λ _ → squash₁) snd

    lift-route : {x y : Carrier} → fst x ≡ fst y → x ≡ y
    lift-route {x} {y} p i = p i , isProp→PathP {B = λ j → Covered (p j)} (λ _ → squash₁) (snd x) (snd y) i

    -- The root contraction and the one under reindexing still differ in
    -- the image. Applying the projection computes to the original routes.
    retains-sites : ∀ {u} (a : Tm G A u)
      (before : Covered (node (inst (inst a ident) ident))) (after : Covered (node (inst a ident))) →
      lift-route {x = _ , before} {y = _ , after} (edge (instId (inst a ident)) refl) ≡
      lift-route {x = _ , before} {y = _ , after} (edge (reindexConv ident (instId a)) refl) → ⊥
    retains-sites a _ _ h = distinct-sites a (cong (cong fst) h)

    accepted-clock : (t : Vertex) → Accept t → isSet Carrier → ⊥
    accepted-clock t@(_ , a) witness h = retains-sites a source target (h _ _ _ _)
      where
      forget-one = edge (instId a) refl
      target : Covered (node (inst a ident))
      target = ∣ (t , witness) , sym forget-one ∣₁
      source : Covered (node (inst (inst a ident) ident))
      source = ∣ (t , witness) , sym (edge (instId (inst a ident)) refl ∙ forget-one) ∣₁

  module Normal = Image T.IsNormal

  result-covers : (t : Vertex) → T.TypedResult t → Normal.Covered (node (snd t))
  result-covers t (v , trace , nf) = ∣ (v , nf) , sym (reduction-path (T.old-trace trace)) ∣₁

  -- Strong normalization supplies double-negation density constructively.
  -- No choice of a normal representative is needed to state this conclusion.
  double-negation-density : (z : Form A) → (Normal.Covered z → ⊥) → ⊥
  double-negation-density = Normal.over-vertices (λ _ f g → funExt (λ _ → isProp⊥ _ _))
    (λ t deny → T.cannot-refute-typed-normalization t (λ result → deny (result-covers t result)))

  stable-descent : ∀ {j} (P : Form A → Type j) (prop : (z : Form A) → isProp (P z))
    (stable : (z : Form A) → ((P z → ⊥) → ⊥) → P z) →
    ((z : Form A) → P z) ≃ ((x : Normal.Carrier) → P (fst x))
  stable-descent = Normal.stable-predicates double-negation-density

  module WithProgress (choose : (t : Vertex) → T.Progress t) where
    covers : (z : Form A) → Normal.Covered z
    covers = Normal.over-vertices (λ _ → squash₁) (λ t → result-covers t (T.normalize-with choose t))

    normal-image : Normal.Carrier ≃ Form A
    normal-image = Normal.whole covers

  -- Distinct contraction sites in the image need no scheduler. If the
  -- image were a set then *any* reachable normal result would contradict
  -- that claim; strong normalization supplies precisely its double negation.
  image-non-set : (t : Vertex) → isSet Normal.Carrier → ⊥
  image-non-set t set = T.cannot-refute-typed-normalization t
    (λ { (v , _ , nf) → Normal.accepted-clock v nf set })

-- Reindexing can introduce a redex even at a normal term. The obligation
-- for lifting a change of context to the images is coverage of the changed
-- representatives. Existing routes then determine the lift on the whole image.
module Change {ℓ j k : Level} (X : Type ℓ) (F : X → Type ℓ) {G D : Type ℓ}
              (A : G → Type ℓ) {s : D → G} (σ : DependentSyntax.Language.Sub X F D G s)
              (P : Representatives.Vertex X F A → Type j)
              (Q : Representatives.Vertex X F (λ d → A (s d)) → Type k) where
  open PureConversionForms.Present X F using (Form; change)
  module Source = Representatives.Image X F A P
  module Target = Representatives.Image X F (λ d → A (s d)) Q

  AtRepresentatives = (r : Source.Representative) → Target.Covered (change σ (Source.include r))
  AtImage = (z : Form A) → Source.Covered z → Target.Covered (change σ z)

  extend-coverage : AtRepresentatives → AtImage
  extend-coverage cover z = Tr.rec squash₁
    (λ { (r , p) → subst Target.Covered (cong (change σ) p) (cover r) })

  obligations : AtRepresentatives ≃ AtImage
  obligations = isoToEquiv (iso extend-coverage (λ k r → k _ ∣ r , refl ∣₁)
    (λ _ → funExt (λ _ → funExt (λ _ → squash₁ _ _))) (λ _ → funExt (λ _ → squash₁ _ _)))

  reindex-image : AtRepresentatives → Source.Carrier → Target.Carrier
  reindex-image cover (z , h) = change σ z , extend-coverage cover z h

  reindex-route : (cover : AtRepresentatives) {x y : Source.Carrier} (e : x ≡ y) →
    cong fst (cong (reindex-image cover) e) ≡ cong (change σ) (cong fst e)
  reindex-route cover e = refl
