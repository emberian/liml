{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockWordLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Int using (ℤ; pos; _+_; -_; -Cancel; inj-z+; isSetℤ; discreteℤ)
open import Cubical.Data.List.Base using (List; length)
open import Cubical.Data.List.FinData using (lookup)
open import Cubical.Data.FinData using (Fin; ∀Dec)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.HITs.S1 as Circle
import ResidentClockPresentation as Presentation
import ReflectedWindingClassification as W
import ReflectedWindingRealization as Source

private
  winding-reverse : (p : Circle.ΩS¹) → Circle.winding (sym p) ≡ - Circle.winding p
  winding-reverse p = inj-z+ {z = Circle.winding p}
    (sym (Circle.winding-hom p (sym p)) ∙ cong Circle.winding (rCancel p)
      ∙ Circle.windingℤLoop (pos 0) ∙ sym (-Cancel (Circle.winding p)))

module OneCut (G : Type) where
  module Gr = Presentation.Graph Unit (λ _ _ → G)
  open Gr using (Word; Equation; idle; forward; backward)
  open Equation

  -- This evaluator uses integer arithmetic alone, including on inverse
  -- letters. It takes the generator degrees as data.
  degree-word : (G → ℤ) → ∀ {x y} → Word x y → ℤ
  degree-word d idle = pos 0
  degree-word d (forward w n) = degree-word d w + d n
  degree-word d (backward w n) = degree-word d w + (- d n)

  Holds : (G → ℤ) → Equation → Type
  Holds d eq = degree-word d (lhs eq) ≡ degree-word d (rhs eq)

  AllHold : (G → ℤ) → List Equation → Type
  AllHold d laws = (j : Fin (length laws)) → Holds d (lookup laws j)

  check : (d : G → ℤ) (laws : List Equation) →
    AllHold d laws ⊎ (Σ[ j ∈ Fin (length laws) ] ¬ Holds d (lookup laws j))
  check d laws = ∀Dec (λ j → Holds d (lookup laws j))
    (λ j → discreteℤ (degree-word d (lhs (lookup laws j))) (degree-word d (rhs (lookup laws j))))

  module Routes (run : G → Circle.ΩS¹) where
    named-degrees : G → ℤ
    named-degrees n = Circle.winding (run n)

    -- Reuse the graph interpreter, including the orientations of inverses.
    module SourceAction = Gr.Action (λ _ → Circle.base) (λ _ _ n → run n)
    open SourceAction using (execute) renaming (archive to archived) public

    observes : ∀ {x y} (w : Word x y) → Circle.ΩS¹
    observes w = cong archived (Gr.route w)

    private
      counts : ∀ {x y} (w : Word x y) → Circle.winding (execute w) ≡ degree-word named-degrees w
      counts idle = Circle.windingℤLoop (pos 0)
      counts (forward w n) = Circle.winding-hom (execute w) (run n)
        ∙ cong (_+ named-degrees n) (counts w)
      counts (backward w n) = Circle.winding-hom (execute w) (sym (run n))
        ∙ cong₂ _+_ (counts w) (winding-reverse (run n))

    degree-correct : ∀ {x y} (w : Word x y) →
      Circle.winding (observes w) ≡ degree-word named-degrees w
    degree-correct w = cong Circle.winding (SourceAction.reads-word w) ∙ counts w

    read-guard : (eq : Equation) → observes (lhs eq) ≡ observes (rhs eq) → Holds named-degrees eq
    read-guard eq h = sym (degree-correct (lhs eq)) ∙ cong Circle.winding h ∙ degree-correct (rhs eq)

    recover-guard : (eq : Equation) → Holds named-degrees eq → observes (lhs eq) ≡ observes (rhs eq)
    recover-guard eq ok = sym (Circle.decodeEncode Circle.base (observes (lhs eq)))
      ∙ cong Circle.intLoop (degree-correct (lhs eq) ∙ ok ∙ sym (degree-correct (rhs eq)))
      ∙ Circle.decodeEncode Circle.base (observes (rhs eq))

    -- A paid word equation acts identically on every dependent ticket.
    -- The single signed ticket returned from zero detects any failed one.
    pay-on : ∀ {ℓ} (F : Circle.S¹ → Type ℓ) (u : F Circle.base) (eq : Equation) →
      Holds named-degrees eq → subst F (observes (lhs eq)) u ≡ subst F (observes (rhs eq)) u
    pay-on F u eq h = cong (λ p → subst F p u) (recover-guard eq h)

    distinguish-on-zero : (eq : Equation) → ¬ Holds named-degrees eq →
      ¬ (subst Circle.helix (observes (lhs eq)) (pos 0) ≡ subst Circle.helix (observes (rhs eq)) (pos 0))
    distinguish-on-zero eq bad h = bad (sym (degree-correct (lhs eq)) ∙ h ∙ degree-correct (rhs eq))

    module With (laws : List Equation) where
      module L = Gr.Laws (Fin (length laws)) (lookup laws)
      module Q = L.Quotient (λ _ → Circle.S¹) (λ _ → Circle.isGroupoidS¹)
      module Pin = Q.Pinned tt Circle.base

      Repair : Type
      Repair = fiber Pin.restrict (archived , refl)

      private
        numerical : Q.Two.Guards archived ≃ AllHold named-degrees laws
        numerical = propBiimpl→Equiv (Q.unique-guard archived) (isPropΠ (λ _ → isSetℤ _ _))
          (λ h j → read-guard (lookup laws j) (h j))
          (λ ok j → recover-guard (lookup laws j) (ok j))

      classify : Repair ≃ AllHold named-degrees laws
      classify = Pin.residual (archived , refl) ∙ₑ numerical

      -- Supply certified names to run only finite integer comparisons.
      -- On failure retain a concrete relator ordinal and both refutations.
      decide-with : (d : G → ℤ) → ((n : G) → d n ≡ named-degrees n) →
        Repair ⊎ (Σ[ j ∈ Fin (length laws) ] ((¬ Holds d (lookup laws j)) × (¬ Repair)))
      decide-with d agrees with check d laws
      ... | inl all = inl (invEq classify (subst (λ ds → AllHold ds laws) (funExt agrees) all))
      ... | inr (j , bad) = inr (j , bad , λ r → bad
        (subst (λ ds → Holds ds (lookup laws j)) (sym (funExt agrees)) (classify .fst r j)))

      decide : Dec Repair
      decide with decide-with named-degrees (λ _ → refl)
      ... | inl r = yes r
      ... | inr (_ , _ , impossible) = no impossible

  -- The circle loop comes from the lexical source method's actual run.
  -- Its winding is definitionally W.degree at the same resident.
  module Archive (methods : G → W.Resident) = Routes (λ n → W.N.route {tt} {tt} (methods n))

-- The emitter interface keeps proof checking parametric in the source
-- program. Instantiating it with the reflected emitter fixes actual source
-- syntax and certified counts for any chosen signed table.
module Compiler (emit : ℤ → W.Resident) (counts : (z : ℤ) → W.degree (emit z) ≡ z) where
  module For (G : Type) (d : G → ℤ) where
    module M = OneCut G
    module A = M.Archive (λ n → emit (d n))
    module With (laws : List M.Gr.Equation) where
      module C = A.With laws
      decide : C.Repair ⊎ (Σ[ j ∈ Fin (length laws) ] ((¬ M.Holds d (lookup laws j)) × (¬ C.Repair)))
      decide = C.decide-with d (λ n i → counts (d n) (~ i))

module Reflected = Compiler W.realize Source.degree-realize

-- Both archives solve a b a⁻¹ = b. For b b = a, one reconstructs a
-- pointed image; the other exposes the second relator as an obstruction.
module TwoMethods where
  open import Cubical.Data.Bool.Base using (Bool; true; false)
  open import Cubical.Data.List.Base using ([]; _∷_)
  import Cubical.Data.FinData.Base as F

  private
    module M = OneCut Bool
    open M.Gr

    a b : Word tt tt
    a = forward idle true
    b = forward idle false
    laws = equate tt tt (backward (forward a false) true) b
         ∷ equate tt tt (forward b false) a ∷ []

    module Four = Reflected.For Bool (λ { true → pos 4 ; false → pos 2 })
    module Three = Reflected.For Bool (λ { true → pos 3 ; false → pos 2 })

    Result : ∀ {A B : Type} → A ⊎ B → Type
    Result {A} (inl _) = A
    Result {B = B} (inr _) = B

    result : ∀ {A B : Type} (v : A ⊎ B) → Result v
    result (inl x) = x
    result (inr x) = x

  module Accepted = Four.With laws
  module Rejected = Three.With laws

  reconstructed : Accepted.C.Repair
  reconstructed = result Accepted.decide

  second-law : fst (result Rejected.decide) ≡ F.one
  second-law = refl

  cannot-reconstruct : ¬ Rejected.C.Repair
  cannot-reconstruct = snd (snd (result Rejected.decide))
