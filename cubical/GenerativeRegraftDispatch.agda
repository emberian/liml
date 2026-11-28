{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftDispatch where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
import GenerativeRequestMeaning
import GenerativeRegraftClocks
import GenerativeSliceEvidence
import GenerativeSliceDescent using (closed-join)
import GenerativeAnnotatedScope as C
import GenerativeTelescope as G
import GenerativeRequestSource as S
import GenerativeSupportMask as M
open import GenerativeSupportClosure using (Closed)
import ResidentLanguage

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ)
  (F : Key → Type ℓ) (receipt : (k : Key) → (Σ Ticket (Answers k)) ≃ F k) where
  private
    module Join = GenerativeRegraftClocks.Model Key Ticket Answers using (module At)
    module Visible = GenerativeSliceEvidence.Model Key Ticket Answers using (visible)
    module Request = GenerativeRequestMeaning.Model Key Ticket Answers F receipt using (module At)
  module P = ResidentLanguage.Machine.P Key F (λ _ q → q) using (Program; Play; call; end; value)

  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    private module Frame = Join.At s m n h k using (Pair; Merge; Captured; carry; record-line)
    T = Visible.visible s (M.join m n) (GenerativeSliceDescent.closed-join s m n h k)
    open Frame public using (Captured)

    -- The returned family and continuation can both inspect the precise
    -- branch arrivals and how the union identifies with each arrival.
    module Issue (valid : G.Valid T) (body : Captured → S.Request T) (home : Captured → Key)
      (Result : Captured → Key → Type ℓ)
      (callback : (z : Captured) (key : Key) → F key → P.Program (Result z) key) where

      module Saved (z : Captured) where
        private module Run = Request.At T (home z) (Result z) (callback z) using (seal; module SourceAt)
        private module Paid = Run.SourceAt (Run.seal valid (body z) (fst (snd z))) using (key-path; dispatch)
        open Paid public using (key-path; dispatch)

        -- Choose any point on the saved key conversion. The grant, next
        -- destination and callback all come from the authored request.
        issue : (i : I) → P.Program (Result z) (home z)
        issue i = P.call (key-path i , fst (dispatch i) , fst (snd (dispatch i))) (snd (snd (dispatch i)))

      module Change {a b : Frame.Pair} (p : a ≡ b) (u : Frame.Merge a) (i : I) where
        line = Frame.record-line p u
        before = Saved.issue (a , u) i
        after = Saved.issue (b , Frame.carry p u) i

        issue-line : PathP (λ j → P.Program (Result (line j)) (home (line j))) before after
        issue-line j = Saved.issue (line j) i

        -- A play includes the actual remote answer and all subsequent
        -- answers of the callback. Replay tracks its end and its value
        -- as the chosen projection paths change.
        module Response (r : P.Play before) where
          received : P.Play after
          received = transport (λ j → P.Play (issue-line j)) r

          evidence : PathP (λ j → P.Play (issue-line j)) r received
          evidence = transport-filler (λ j → P.Play (issue-line j)) r

          terminal : P.end before r ≡ P.end after received
          terminal j = P.end (issue-line j) (evidence j)

          returned : PathP (λ j → Result (line j) (terminal j)) (P.value before r) (P.value after received)
          returned j = P.value (issue-line j) (evidence j)
