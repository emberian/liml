{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentPortSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; equivEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; squash₁)
open import Cubical.Data.Bool using (Bool; false; not; not≢const)
open import Cubical.Data.Empty using (⊥)
import TwoPort as P
import DependentSyntax as Syntax

private
  B = P.TwoPort

-- Selecting the other port twice recovers the first port. This definition
-- only consults the chosen port and the interface's invariant.
other : (T : B) → P.Address T → P.Address T
other T p = fst (P.respond T p)

other² : (T : B) (p : P.Address T) → other T (other T p) ≡ p
other² T p = cong fst (snd (P.unique-reply T (other T p))
  (p , λ eq → snd (P.respond T p) (sym eq)))

other-equiv : (T : B) → P.Address T ≃ P.Address T
other-equiv T = isoToEquiv (iso (other T) (other T) (other² T) (other² T))

-- A loop for every presentation, without choosing labels for that presentation.
turn : (T : B) → T ≡ T
turn T i .fst = ua (other-equiv T) i
turn T i .snd = cert i
  where
  cert : PathP (λ j → ∥ Bool ≃ ua (other-equiv T) j ∥₁) (snd T) (snd T)
  cert = isProp→PathP (λ _ → squash₁) (snd T) (snd T)

turn-moves : (T : B) (p : P.Address T) → (turn T ≡ refl) → ⊥
turn-moves T p same = snd (P.respond T p) (sym (uaβ (other-equiv T) p)
                    ∙ cong (λ r → subst P.Address r p) same
                    ∙ substRefl {B = P.Address} {x = T} p)

identity-automorphism : idEquiv B ≡ idEquiv B
identity-automorphism = equivEq (funExt turn)

identity-presentation : B ≡ B
identity-presentation = ua (idEquiv B)

presentation-square : identity-presentation ≡ identity-presentation
presentation-square = cong ua identity-automorphism

lower-subst : ∀ {ℓ₁ ℓ₂ j} {A : Type ℓ₁} (F : A → Type ℓ₂)
              {x y : A} (p : x ≡ y) (u : F x) →
              lower (subst (λ a → Lift {j = j} (F a)) p (lift u)) ≡ subst F p u
lower-subst {j = j} F p u = sym (fromPathP
  (λ i → lower (subst-filler (λ a → Lift {j = j} (F a)) p (lift u) i)))

-- The same typed source term coe is used first at the port level, then at
-- the level of whole interface types. These signatures select the primitive
-- object and its evidence family. Everything in the term uses object syntax.
module Port = Syntax.Language B (λ T → Lift {j = ℓ-suc ℓ-zero} (P.Address T))

run-port : {T U : B} → T ≡ U → P.Address T → P.Address U
run-port {T} {U} r a = lower (Port.evalCarry (T , U , r , lift a))

run-port-correct : {T U : B} (r : T ≡ U) (a : P.Address T) →
                   run-port r a ≡ subst P.Address r a
run-port-correct {T} {U} r a = cong lower (Port.carry-β T U r (lift a))
                            ∙ lower-subst {j = ℓ-suc ℓ-zero} P.Address r a

run-swapped-port : (a : Bool) → run-port P.swap a ≡ not a
run-swapped-port a = run-port-correct P.swap a ∙ P.rename a

module OwnedPort = Syntax.Language B P.Owned

-- This reindexes the board and its open-slot witness as well as its address.
run-owned : (o : P.Owned P.standard) →
            (OwnedPort.evalCarry (P.standard , P.standard , P.swap , o) .snd .fst)
            ≡ not (o .snd .fst)
run-owned o = cong (λ moved → moved .snd .fst)
                   (OwnedPort.carry-β P.standard P.standard P.swap o)
            ∙ P.owned-swap o

module Large = Syntax.Language Type₁ (λ T → Lift {j = ℓ-suc (ℓ-suc ℓ-zero)} T)

run-interface : B ≡ B → B
run-interface p = lower (Large.evalCarry (B , B , p , lift P.standard))

run-equivalence : (e : B ≃ B) → run-interface (ua e) ≡ fst e P.standard
run-equivalence e = cong lower (Large.carry-β B B (ua e) (lift P.standard))
                  ∙ lower-subst {j = ℓ-suc (ℓ-suc ℓ-zero)} (λ T → T) (ua e) P.standard
                  ∙ uaβ e P.standard

-- A second path, between equalities of whole interface types, induces a
-- first path between outputs. Following the computation rule along the
-- square converts a proposed constant output path into an impossible
-- fixed selected port on the concrete Boolean presentation.
program-observes-square : cong run-interface presentation-square ≡ refl → ⊥
program-observes-square constant = turn-moves P.standard false
  (transport (λ j → (λ i → run-equivalence (identity-automorphism i) j) ≡ refl) constant)

square-distinct : presentation-square ≡ refl → ⊥
square-distinct same = program-observes-square (cong (cong run-interface) same)

-- Evaluate the second-dimensional source constructor itself in the same
-- environment. Its result is a value in the identity type of carried
-- interface presentations. An equality to reflexivity would erase the
-- change that a subsequent port selection can detect.
carried-square : run-interface identity-presentation ≡ run-interface identity-presentation
carried-square = cong lower (Large.evalCarrySquare B B presentation-square (lift P.standard))

carried-square-distinct : carried-square ≡ refl → ⊥
carried-square-distinct = program-observes-square

-- Read the returned interface in its original Boolean presentation, using
-- the computation path at the identity equivalence as the labeling.
to-standard : run-interface identity-presentation ≡ P.standard
to-standard = run-equivalence (idEquiv B)

read-port : P.Address (run-interface identity-presentation) → Bool
read-port = subst P.Address to-standard

-- Measuring after going around the returned loop flips either observed bit.
-- The square of computation paths transports this measurement back to the
-- labeled presentation, where uniqueness identifies the other address.
observed-bit : (a : P.Address (run-interface identity-presentation)) →
               read-port (subst P.Address carried-square a) ≡ not (read-port a)
observed-bit a = fromPathP {A = λ j → P.Address (to-standard j)}
                   (λ j → subst P.Address (λ i → run-equivalence (identity-automorphism i) j)
                              (subst-filler P.Address to-standard a j))
               ∙ uaβ (other-equiv P.standard) (read-port a)
               ∙ cong fst (snd (P.unique-reply P.standard (read-port a))
                            (not (read-port a) , not≢const (read-port a)))

-- A second resident consumes the first resident's result as its path
-- input. This composes two typed source programs via their evaluated data.
resident-readback : (a : P.Address (run-interface identity-presentation)) →
                    read-port (run-port carried-square a) ≡ not (read-port a)
resident-readback a = cong read-port (run-port-correct carried-square a) ∙ observed-bit a
