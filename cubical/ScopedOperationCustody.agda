{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationCustody where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Data.Nat.Base using (ℕ)
import ResidentProtocol as RP
import ResidentCustody as C
import ResidentCustodyFork as Fork
import ScopedOperation as SO
import ScopedOperationFrontier as F

module At {ℓ} (S : RP.Signature ℓ ℓ ℓ) (op : SO.Operation (RP.Signature.World S))
    (m : SO.One.Method S op) (w : RP.Signature.World S) (a : SO.Operation.Arg op w)
    (policy : C.Policy S) (initial : C.Policy.State policy w) where
  module Call = F.One.Call S op m w a
  module W = C.Under policy

  module Saved (n : ℕ) (s : W.C.Trace n Call.method) where
    GrantHistory = W.PrefixGrants n Call.method initial s

    -- The source operation can return at a different world. Its lexical
    -- caller uses the method's actual result, route and proof of law.
    module Caller {b} {B : W.P.World → Type b} (k : Call.Tail B) where
      module K = W.Capture (Call.continue k)
      image : W.R.Play (W.watch (Call.run k) initial) → W.C.Trace n Call.method
      image = K.photograph n Call.method initial

      open-at-receiver : fiber image s ≃ (Σ[ g ∈ GrantHistory ]
        W.R.Play (W.watch (K.K.resume n Call.method s) (W.remaining n Call.method initial s g)))
      open-at-receiver = K.reissue n Call.method initial s

    module Branches {b c} {B : W.P.World → Type b} {D : W.P.World → Type c}
        (k : Call.Tail B) (k′ : Call.Tail D) where
      module Comparison = Fork.Calls policy Call.method initial n s (Call.continue k) (Call.continue k′)
      open Comparison public using (fork; merge)
