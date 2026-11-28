{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockPresentationAlias where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Equiv using (_≃_; fiber; equiv-proof)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
import ResidentClockPresentation as Clock

-- A definitional generator is a pair of cells: a named edge and a
-- square assigning that edge to one existing route. The route can be
-- nontrivial and its cut endpoints can differ. Many names may alias it.
module Declare {ℓ r} {Before : Type ℓ} (Name : Type r)
  (start finish : Name → Before) (word : (n : Name) → start n ≡ finish n) where
  data After : Type (ℓ-max ℓ r) where
    keep : Before → After
    alias : (n : Name) → keep (start n) ≡ keep (finish n)
    definition : (n : Name) → alias n ≡ cong keep (word n)

  inline : After → Before
  inline (keep x) = x
  inline (alias n i) = word n i
  inline (definition n i j) = word n j

  -- A deformation fixing every old cut, edge, and higher cell. On the
  -- added edge the homotopy runs along its authored defining square.
  contract-alias : (x : After) → keep (inline x) ≡ x
  contract-alias (keep x) i = keep x
  contract-alias (alias n j) i = definition n (~ i) j
  contract-alias (definition n j k) i = definition n (j ∨ ~ i) k

  same-clock : Before ≃ After
  same-clock = isoToEquiv (iso keep inline contract-alias (λ _ → refl))

  groupoid : isGroupoid Before → isGroupoid After
  groupoid = isOfHLevelRespectEquiv 3 same-clock

  -- Reply families may depend on the new chart and carry cells at
  -- arbitrary height. Restriction keeps the old source term exactly.
  module Readout {k} (P : After → Type k) where
    New = (x : After) → P x
    Old = (x : Before) → P (keep x)

    restrict : New → Old
    restrict s x = s (keep x)

    extend : Old → New
    extend old x = subst P (contract-alias x) (old (inline x))

    readouts : New ≃ Old
    readouts = isoToEquiv (iso restrict extend
      (λ f → funExt λ x → substRefl {B = P} (f x))
      (λ f → funExt λ x → fromPathP (λ i → f (contract-alias x i))))

    run-alias : (s : New) (n : Name) → PathP
      (λ i → PathP (λ j → P (definition n i j)) (s (keep (start n))) (s (keep (finish n))))
      (cong s (alias n)) (cong (restrict s) (word n))
    run-alias s n i j = s (definition n i j)

    module Saved {e} (Receipt : Old → Type e) where
      carry : Σ New (λ s → Receipt (restrict s)) ≃ Σ Old Receipt
      carry = Σ-cong-equiv-fst {B = Receipt} readouts

      unique-reconstruction : (old : Σ Old Receipt) → isContr (fiber (fst carry) old)
      unique-reconstruction old = snd carry .equiv-proof old

-- An authored word in an existing LIML presentation supplies such an
-- alias on either its raw clock or its groupoid completion.
module GivenWords {ℓ r s} {Cut : Type ℓ} {Op : Cut → Cut → Type ℓ}
  {R : Type r} (relations : R → Clock.Graph.Equation Cut Op)
  (Name : Type s) (start finish : Name → Cut)
  (word : (n : Name) → Clock.Graph.Word Cut Op (start n) (finish n)) where
  module G = Clock.Graph Cut Op
  module L = G.Laws R relations

  module Raw = Declare Name (λ n → L.keep (G.Free.node (start n)))
    (λ n → L.keep (G.Free.node (finish n))) (λ n → cong L.keep (G.route (word n)))

  module Quotient = Declare Name (λ n → L.project (G.Free.node (start n)))
    (λ n → L.project (G.Free.node (finish n))) (λ n → cong L.project (G.route (word n)))
