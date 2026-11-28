{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCaptureReply where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeCaptureItinerary
import GenerativeSliceEvidence
import GenerativeUnpinnedCapture
import GenerativeItineraryHole
import GenerativeSupportMask as M
import GenerativeSupportOverlap as Inter
import GenerativeSupportTerms as Short
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Join = GenerativeUnpinnedCapture.Model Key Ticket Answers using (module Branches)
    module Cut = GenerativeSliceEvidence.Model Key Ticket Answers using (visible)
    module Walk = GenerativeCaptureItinerary.Model Key Ticket Answers using (describe; module Next)

  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n)
    (x : Join.Branches.W s m n h k) (y : Join.Branches.E s m n h k) where
    private
      module J = Join.Branches s m n h k using (left; right; views; residual)
      common = Cut.visible s (Inter.meet m n) (Inter.closed-meet s m n h k)
    module Route = GenerativeCaptureItinerary.Itinerary (Walk.describe common (J.left x) (J.right y))
      using (Payments; inspect; replay)
    Merges = fiber J.views (x , y)

    -- Every independently captured pair exposes its entire ordered
    -- telescope of value and warrant motions through the common view.
    inspect : Merges ≃ Route.Payments
    inspect = J.residual x y ∙ₑ Route.inspect

  module Newest {Γ a} (s : C.ScopeCode Γ) (B : N.FormCode Γ a) (m n : M.Mask Γ)
    (h : Closed s m) (k : Closed s n) (p : M.usedF B M.⊆ m) (q : M.usedF B M.⊆ n) where
    private
      module J = Join.Branches (C.snocC s B) (M.mark m true) (M.mark n true) (h , p) (k , q)
        using (W; E; left; right; views; residual)
      common = Inter.meet m n
      previous = Cut.visible s common (Inter.closed-meet s m n h k)
      fee = N.family (fst (Short.scopeF common B (Inter.bounds (M.usedF B) m n p q)))

    module Arrivals (x : J.W) (y : J.E) where
      private
        west = J.left x
        east = J.right y
        earlier = Walk.describe previous (fst west) (fst east)
        module Last = Walk.Next previous fee (fst west) (fst (snd west)) (snd (snd west))
          (fst east) (fst (snd east)) (snd (snd east)) earlier using (Choices; Reply; classify)

      Merge = fiber J.views (x , y)
      open Last public using (Choices; Reply)
      classify : Merge ≃ Σ Choices Reply
      classify = J.residual x y ∙ₑ Last.classify

      -- The resident protocol exposes the unpaid displayed warrant path
      -- as the *answer type at the saved route*. A play constructs the
      -- actual merged world and both projection paths, and returns proof
      -- that the old itinerary and newest raw value motion were kept.
      module Resident = GenerativeItineraryHole.Hole Merge Choices Reply classify
        using (stop; exact; State; parked; resumed; signature; module P; module At)
