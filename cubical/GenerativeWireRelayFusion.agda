{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireRelayFusion where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeEnvironmentRelay
import GenerativeWireShipment as Wire
import GenerativeWireDispatch
import GenerativeWireRelay

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module E = GenerativeWireDispatch.Model Key Ticket Answers using (module At)
  module Rel = GenerativeEnvironmentRelay.Model Key Ticket Answers using (module Hops)

  module At {Γ Δ Θ a b} (l r : Wire.Payload)
    (accepted : GenerativeWireRelay.Check.Receipt {Γ} {Δ} {Θ} {a} {b} l r) where
    private module Check = GenerativeWireRelay.Check {Γ} {Δ} {Θ} {a} {b} l r using (module Compile)
    private module C = Check.Compile accepted using (module R; origin; before; after; target; σ; τ; left; first; seam; second)
    private module First = E.At (fst C.R.first) using (module Loaded; family)
    private module Lhs = First.Loaded C.left using (local)
    module Chain = Rel.Hops {s = C.origin} {C.before} {C.after} {C.target}
      C.σ L.idS C.τ C.first C.seam C.second
    module Call = Chain.Call First.family Lhs.local

    -- The compiler uses each input receipt and the checked middle
    -- redeclaration to inline the two programs. Its action agrees on all
    -- proof-valued worlds and on the tracking path of each old variable.
    open Chain public using (direct; staged; fusion)
    open Call public using (result; execute)
