{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientClockPolicy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; pos0+)
open import Cubical.Data.List.Base using ([])
open import Cubical.Data.Nat.Base using (ℕ)
open import ReplyUniverse using (Words; Addr; address; ground)
import ReplyUniverseProjection as Cut
import NativeReplyWinding as History
import ScopedClientGround as Ground
import ScopedOperation as O
import ScopedOperationSource as Src

-- Public descriptor: the provider may select a signed coordinate and must
-- return current grant evidence at that coordinate. Its representation or
-- program text never occurs in the interface or the independently written client.
module S = Ground.Scope (Cut.Allowed History.table) History.Fixed (λ _ → ℤ) (λ _ z → History.address-of z)
open S using (module L; module M)

Provider = ℤ → ℤ

select : Provider → History.Fixed → ℤ
select policy h = policy (History.measure (fst h))

compiled : Provider → L.Method
compiled f w h = Src.compile (S.method (select f) w h)

-- The first pending request is a public question. An independent observer
-- reads it without needing a grant to schedule a response. This is a
-- stronger observation than whether one fixed candidate is accepted.
observe : ∀ {w} → M.P.Program S.Out w → ℤ
observe {w} (M.P.call (M.supply A) _) = read (address A w)
  where
  read : Addr → ℤ
  read (ground 13 k) = pos k
  read (ground 14 k) = negsuc k
  read _ = pos 0
observe _ = pos 0

sample : ℤ → History.Fixed
sample z = History.run z , History.packet-constant z

private
  reading : ∀ z w → observe {w} (M.P.call (M.supply (History.address-of z))
    (λ (v : M.C.Entry (address (History.address-of z) w)) → M.P.ret (fst v))) ≡ z
  reading (pos _) w = refl
  reading (negsuc _) w = refl

actual-selection : ∀ f w h → observe (S.heap (compiled f) (S.client w h)) ≡ f (History.measure (fst h))
actual-selection f w h = cong observe (S.whole-run (select f) w h) ∙ reading (select f h) w

-- A single client body probes the entire action. Each input is the same
-- complete proof-bearing run for both providers, at the same receiving cut.
read-at : ∀ f z → observe (S.heap (compiled f) (S.client [] (sample z))) ≡ f z
read-at f z = actual-selection f [] (sample z) ∙ cong f (History.reads z)

module Exports {a} (Authored : Type a) (meaning : Authored → Provider) where
  -- Instantiate Authored with a source grammar and meaning with its evaluator.
  -- The theorem never needs a quotation of arbitrary functions to executable code.
  module Via {b} (Package : Type b) (export : Authored → Package) where
    Action = Σ[ eval ∈ (Package → Provider) ] ((d : Authored) (z : ℤ) → eval (export d) z ≡ meaning d z)

    Host = (view : Package) (B : Words → Type) (w : Words) →
      Src.Source (O.Extend M.signature S.lookup) B w → M.P.Program B w

    Linked = Σ[ run ∈ Host ] ((d : Authored) (B : Words → Type) (w : Words)
      (c : Src.Source (O.Extend M.signature S.lookup) B w) →
      run (export d) B w c ≡ S.heap (compiled (meaning d)) c)

    -- An arbitrary heap implementation can consume these clients iff its
    -- public package lets it evaluate the published policy pointwise. The
    -- tests used in the forward direction just inspect the next question.
    -- The reverse direction reconstructs whole dependent primitive programs.
    evaluate : Linked → Action
    evaluate (host , law) = (λ pkg z → observe (host pkg S.Out [] (S.client [] (sample z)))) ,
      λ d z → cong observe (law d S.Out [] (S.client [] (sample z))) ∙ read-at (meaning d) z

    link : Action → Linked
    link (eval , agrees) = (λ pkg _ _ → S.heap (compiled (eval pkg))) ,
      λ d _ _ c → cong (λ f → S.heap (compiled f) c) (funExt (agrees d))

    distinguishes : Linked → (d e : Authored) → export d ≡ export e → meaning d ≡ meaning e
    distinguishes links d e same = funExt λ z → sym (snd (evaluate links) d z) ∙
      cong (λ pkg → fst (evaluate links) pkg z) same ∙ snd (evaluate links) e z

-- This unbounded family needs no arbitrary semantic function as code.
-- A provider captures one signed offset with its local law. Any package
-- sufficient for all clients must distinguish every two distinct offsets.
module Shifts where
  shift : ℤ → Provider
  shift k z = z + k

  module E = Exports ℤ shift
  module Package {b} (P : Type b) (send : ℤ → P) where
    module V = E.Via P send

    separates : V.Linked → (j k : ℤ) → send j ≡ send k → j ≡ k
    separates served j k same = pos0+ j ∙ cong (λ f → f (pos 0)) (V.distinguishes served j k same)
      ∙ sym (pos0+ k)

  module Direct = E.Via ℤ (λ k → k)
  signed-closure : Direct.Linked
  signed-closure = Direct.link (shift , λ _ _ → refl)
