{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchArchiveStability where

open import Cubical.Foundations.Prelude
import PureLambdaStability as Stable
import GenerativeTelescope as G
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeBranchArchive as W
import GenerativeBranchRun
import GenerativeBranchReadback

private
  input : ∀ {Γ} (s : G.Tel Γ) (x : A.Input Γ) (h : A.At.InputOK s x) → A.quoteInput (A.At.openInput s x h) ≡ x
  input s (A.pair k t) (kd , td) i = A.pair (Stable.normal-stable k i) (Stable.normal-stable t i)

mutual
  -- A receiver can reissue every admitted wire exactly, including the
  -- untouched sibling after opening a deep branch under the incoming key.
  reissue : ∀ {Addr Γ} (s : G.Tel Γ) (b : W.Block Addr Γ) (ok : W.Receipt s b) →
    W.archive (W.reopen s b ok) ≡ b
  reissue s (W.demand p r) (h , g) i = W.demand (input s p h i) (reissueWays s r h g i)

  reissueWays : ∀ {Addr Γ} (s : G.Tel Γ) {p : A.Input Γ} (r : W.Ways Addr Γ p)
    (h : A.At.InputOK s p) (g : W.WayReceipt s r) →
    PathP (λ i → W.Ways Addr Γ (input s p h i)) (W.quoteWays (W.openWays s r h g)) r
  reissueWays s {p} (W.finish d) h g i = W.finish (input (W.incoming s p) d g i)
  reissueWays s {p} (W.follow d t) h (g , ok) i =
    W.follow (input (W.incoming s p) d g i) (reissue (Q.output s) t ok i)
  reissueWays s {p} (W.inspect a d y n) h (g , l , r) i =
    W.inspect a (input (W.incoming s p) d g i) (reissueWays s y h l i) (reissueWays s n h r i)

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Scope = GenerativeBranchRun.Model Addr K T Answers using (module M; module Installed; Environment)

  module Installed (table : Scope.M.Installation) where
    private module R = Scope.Installed table using (run; Resident)
    private module N = GenerativeBranchReadback.Model.Installed Addr K T Answers table using (same)

    -- Neither vat needs an original author or a canonical admission.
    -- The receivers may also move the paid scope and the physical cut
    -- along supplied paths, retaining higher proofs carried by both.
    recheck : ∀ {Γ} {s : G.Tel Γ} (v : G.Valid s) (b : W.Block Addr Γ) (l r : W.Receipt s b)
      {e e′ : Scope.Environment s} (scope : e ≡ e′) {c c′ : K} (clock : c ≡ c′) →
      PathP (λ i → R.Resident (clock i)) (R.run (W.reopen s b l) e c) (R.run (W.reopen s b r) e′ c′)
    recheck {s = s} v b l r scope clock i = same-cut (scope i) (clock i) i
      where
      code = reissue s b l
      back = transport-filler (λ j → W.Receipt s (code (~ j))) r
      same-cut : (e : Scope.Environment s) (c : K) →
        R.run (W.reopen s b l) e c ≡ R.run (W.reopen s b r) e c
      same-cut e c = N.same v (W.reopen s b l) (back i1) e c ∙
        (λ j → R.run (W.reopen s (code j) (back (~ j))) e c)
