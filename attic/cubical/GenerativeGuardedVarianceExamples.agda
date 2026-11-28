{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedVarianceExamples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import GenerativeGuardedFamilyModel as Model
import GenerativeGuardedFamilyMeaning as Meaning
import GenerativeGuardedVariance as Variance
import GenerativeGuardedVarianceWitness as Witness

private
  sig = Model.boolean Unit
  module B = Meaning.Over sig Bool Unit
  module V = Variance.Over sig Unit
  module F = Witness.Over sig Unit
  module S = V.S

-- Both sides can witness 'there is a true read'. The old false grant
-- cannot contribute a proof to this family. Requiring a structural
-- simulation at that grant would nevertheless demand an identification
-- of an unequal pair of points with an equal pair.
module ProductiveChoice where
  table : B.Registry
  B.Registry.Carrier table _ = Bool
  B.Registry.literal table b = b
  B.Registry.Permit table false _ _ = Bool
  B.Registry.Permit table true _ _ = Unit
  B.Registry.read table false _ _ b = b
  B.Registry.read table true _ _ _ = true

  old new : V.Frame []
  old = V.frame Bool Unit table false (λ p → p) tt*
  new = V.frame Bool Unit table true (λ p → p) tt*

  demand : S.Family Unit []
  demand = S.ask tt tt (S.same (S.bound S.here) (S.constant true))

  witness : V.Frame.At old demand
  witness = true , refl

  migrate : (v : V.Frame.At old demand) → F.Focus demand old new v
  migrate (g , h) = tt , (λ i → Bool , h i , true)

  received : V.Frame.At new demand
  received = F.run demand old new witness (migrate witness)

  no-uniform-simulation : V.Residual demand old new → ⊥
  no-uniform-simulation r = false≢true (subst V.equation (sym (snd (r false))) refl)

-- An unrestricted logical function can implement the target handler
-- from scratch. Even the witness-focused residual needs an old grant
-- to answer the single new call; in this example none exists.
module FreshHandler where
  table : B.Registry
  B.Registry.Carrier table _ = Bool
  B.Registry.literal table b = b
  B.Registry.Permit table false _ _ = ⊥
  B.Registry.Permit table true _ _ = Unit
  B.Registry.read table false _ _ ()
  B.Registry.read table true _ _ _ = true

  old new : V.Frame []
  old = V.frame Bool Unit table false (λ p → p) tt*
  new = V.frame Bool Unit table true (λ p → p) tt*

  handler : S.Family Unit []
  handler = S.each tt tt S.one

  vacant : V.Frame.At old handler
  vacant ()

  implements : V.Frame.At old handler → V.Frame.At new handler
  implements _ _ = tt*

  no-focused-simulation : F.Focus handler old new vacant → ⊥
  no-focused-simulation r = fst (r tt)

-- Each grant carries a visible bit and an independent proof-relevant
-- token. Pull the universal input back along token negation; send an
-- existential result forward without changing its selected grant.
-- The output value of the query's read is unchanged throughout, but
-- the selected grant reveals which of the two old inputs was served.
module GrantIdentity where
  table : B.Registry
  B.Registry.Carrier table _ = Bool
  B.Registry.literal table b = b
  B.Registry.Permit table _ _ _ = Bool × Bool
  B.Registry.read table _ _ _ = fst

  old new : V.Frame []
  old = V.frame Bool Unit table false (λ p → p) tt*
  new = V.frame Bool Unit table true (λ p → p) tt*

  echo : S.Family Unit []
  echo = S.each tt tt (S.ask tt tt (S.same (S.bound S.here) (S.bound (S.there S.here))))

  resident : V.Frame.At old echo
  resident g = g , refl

  migrate : V.Residual echo old new
  migrate (v , t) = (v , not t) , (λ g → g , refl)

  archived : V.Frame.At new echo
  archived = V.run echo old new migrate resident

  chose-old-token : (v t : Bool) → fst (archived (v , t)) ≡ (v , not t)
  chose-old-token _ _ = refl

  distinct-from-copy : archived ≡ resident → ⊥
  distinct-from-copy h = false≢true (sym (cong (λ f → snd (fst (f (false , false)))) h))
