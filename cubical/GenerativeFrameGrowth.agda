{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFrameGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; _≟_)
open import Cubical.Data.List.Base using (List; [])
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Pushout.Base using (Pushout)
import ConversionFrameFlight as Clock
import ConversionFrameFlightAdmission as Ticket
import GenerativeNativeCut as Native
import GenerativeNativeReplyGrowth
import GenerativeGroundStore as Store
import GenerativeGroundSelectors as Q
import GenerativeTelescope as G
import GenerativeRequestSource as S

-- The worker accepts only the current table. Its two real directions
-- agree on packed tickets because each swap is its own inverse.
module Worker (table : List Native.Fact) (home : Bool) (route : Clock.Word)
  {Γ} {T : G.Tel Γ} (g : Q.Ground Γ) (req : S.Request T) (ρ : Store.D.Env Γ) where
  private
    E = Native.In table
    dst = Clock.port home route
    move = Ticket.move route
    module C = Native.Cut.At E home g req ρ dst move move using (Issue)
    module At = GenerativeNativeReplyGrowth.At E home g req ρ dst move move using (module Open)

  module Arrivals (paid : C.Issue) {o n b} {Old : Type o} {New : Type n} {Seam : Type b}
    (l : Seam → Old) (r : Seam → New) (reply : Pushout l r → ℕ) where
    private module Run = At.Open paid l r reply
    open Run using (Saved; Residual; resume; alias-old; one-grant; module Predicate; module Await) public

    module Recover (old : Saved) (checked : List Old) where
      open Run.Table (Native.table-prop table) old checked
        using (module Full; saved-full; receipts; Hit; Missing; minimal; all-resumptions; denied) public

    -- The table decides payment at each concrete coordinate; completeness
    -- needs neither an enumeration of the old cases nor decidability of
    -- the image of the old reply family.
    module AllOld (old : Saved) where
      private module R = Run.Table (Native.table-prop table) old []
      open R.AllOld (λ f → Native.has table f ≟ true)
        using (Before; before-paid; Independent; full) public
