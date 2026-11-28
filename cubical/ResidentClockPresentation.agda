{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; fiberProjEquiv)
import Cubical.HITs.GroupoidTruncation as Tr
import ReflectedWinding

-- A receipt can pin a cut, name a collection of old readings, or contain
-- dependencies of its own. Preserve the particular receipt and its path.
private
  module Relative {a b c} {A : Type a} {B : Type b} {C : B → Type c}
    (decode : A ≃ Σ B C) {k} (K : B → Type k) where
    keep-receipt : Σ A (λ x → K (fst (fst decode x))) → Σ B K
    keep-receipt (x , k) = fst (fst decode x) , k

    classify : (old : Σ B K) → fiber keep-receipt old ≃ C (fst old)
    classify old = Σ-cong-equiv-fst {B = λ s → fst s ≡ old} present
      ∙ₑ invEquiv (fiberProjEquiv (Σ B K) (λ s → C (fst s)) old)
      where
      present : Σ A (λ x → K (fst (fst decode x))) ≃ Σ (Σ B K) (λ s → C (fst s))
      present = Σ-cong-equiv-fst {B = λ s → K (fst s)} decode
        ∙ₑ isoToEquiv (iso (λ { ((o , c) , k) → (o , k) , c })
          (λ { ((o , k) , c) → (o , c) , k }) (λ _ → refl) (λ _ → refl))

-- Champin, Mimram & Oleon, FSCD 2024, §3 and §5
-- (doi:10.4230/LIPIcs.FSCD.2024.6). Start with the same free key graph
-- embedded in LIML's reflected key syntax. Attach cells separately so
-- that both faces can be computed from arbitrarily long signed words.
module Graph {ℓ} (Cut : Type ℓ) (Name : Cut → Cut → Type ℓ) where
  module Free = ReflectedWinding.Ground Cut Name
  open Free using (Clock; node; edge)

  data Word : Cut → Cut → Type ℓ where
    idle : ∀ {x} → Word x x
    forward : ∀ {x y z} → Word x y → Name y z → Word x z
    backward : ∀ {x y z} → Word x y → Name z y → Word x z

  route : ∀ {x y} → Word x y → node x ≡ node y
  route idle = refl
  route (forward w n) = route w ∙ edge _ _ n
  route (backward w n) = route w ∙ sym (edge _ _ n)

  module Action {a} {A : Type a} (at : Cut → A)
    (run : ∀ x y → Name x y → at x ≡ at y) where
    archive : Clock → A
    archive (node x) = at x
    archive (edge x y op i) = run x y op i

    execute : ∀ {x y} → Word x y → at x ≡ at y
    execute idle = refl
    execute (forward w op) = execute w ∙ run _ _ op
    execute (backward w op) = execute w ∙ sym (run _ _ op)

    reads-word : ∀ {x y} (w : Word x y) → cong archive (route w) ≡ execute w
    reads-word idle = refl
    reads-word (forward w op) =
      cong-∙ archive (route w) (edge _ _ op) ∙ cong (_∙ run _ _ op) (reads-word w)
    reads-word (backward w op) =
      cong-∙ archive (route w) (sym (edge _ _ op)) ∙ cong (_∙ sym (run _ _ op)) (reads-word w)

  record Equation : Type ℓ where
    constructor equate
    field
      start finish : Cut
      lhs rhs : Word start finish

  module Laws {r} (R : Type r) (law : R → Equation) where
    open Equation

    data Skeleton : Type (ℓ-max ℓ r) where
      keep : Clock → Skeleton
      cell : (j : R) → cong keep (route (lhs (law j))) ≡ cong keep (route (rhs (law j)))

    Presented = Tr.∥ Skeleton ∥₃
    project = λ (x : Clock) → Tr.∣ keep x ∣₃

    -- The raw two-skeleton retains higher choices between relation
    -- fillers. Even a family of untruncated reply types can live here.
    module Raw {e} (P : Skeleton → Type e) where
      Before = (x : Clock) → P (keep x)
      After = (s : Skeleton) → P s

      Guards : Before → Type _
      Guards old = (j : R) → SquareP (λ i k → P (cell j i k))
        (λ k → old (route (lhs (law j)) k)) (λ k → old (route (rhs (law j)) k))
        (λ _ → old (node (start (law j)))) (λ _ → old (node (finish (law j))))

      inspect : After → Σ Before Guards
      inspect f = (λ x → f (keep x)) , λ j i k → f (cell j i k)

      install : Σ Before Guards → After
      install (old , fill) (keep x) = old x
      install (old , fill) (cell j i k) = fill j i k

      private
        eta : (s : After) → install (inspect s) ≡ s
        eta s i (keep x) = s (keep x)
        eta s i (cell j k l) = s (cell j k l)

      coordinates : After ≃ Σ Before Guards
      coordinates = isoToEquiv (iso inspect install (λ _ → refl) eta)

      module Receipt {k} (K : Before → Type k) = Relative coordinates K

    -- For groupoid-valued replies the higher truncation introduces no
    -- further obligation. The old section is a function on the whole
    -- free graph and can inspect its endpoints as well as its edges.
    module Quotient {e} (P : Presented → Type e) (groupoids : ∀ z → isGroupoid (P z)) where
      module Two = Raw (λ z → P Tr.∣ z ∣₃)
      After = (z : Presented) → P z

      to-two : After ≃ Two.After
      to-two = isoToEquiv (iso (λ s z → s Tr.∣ z ∣₃) (Tr.elim groupoids) (λ _ → refl)
        (λ s → funExt (Tr.elim (λ z → isSet→isGroupoid (groupoids z _ _)) (λ _ → refl))))

      coordinates : After ≃ Σ Two.Before Two.Guards
      coordinates = to-two ∙ₑ Two.coordinates

      module Receipt {k} (K : Two.Before → Type k) = Relative coordinates K

      module Pinned (cut : Cut) (u : P (project (node cut))) where
        module Pin = Receipt (λ f → f (node cut) ≡ u)
        restrict = Pin.keep-receipt
        residual = Pin.classify

      unique-guard : (old : Two.Before) → isProp (Two.Guards old)
      unique-guard old = isPropΠ (λ j → isOfHLevelPathP' 1 (isOfHLevelPathP' 2 (groupoids _) _ _) _ _)
