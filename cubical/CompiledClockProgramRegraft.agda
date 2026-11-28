{-# OPTIONS --cubical --safe --guardedness #-}
module CompiledClockProgramRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (zero; suc)
import ClockProofTransformer as P
import ReflectedClockProofProgram as T
import ReflectedRequestClockSheetSource as S
import ReflectedFaceRegraft as F
import ReflectedClockCoalescence as C
import RequestClockSheetGrowth as G

-- The machine's integer result chooses the same relative extension of
-- the stationary-circle policy as the entire interpreted proof program.
-- The equality is about the installed family together with its old-cut
-- agreement. The classifier is an equivalence on that full space.
execute : P.Program → ℤ → ℤ
execute f n = P.score f · n

select : (f : P.Program) (a : T.Offered) →
  F.install (T.transform f a) ≡ F.install (S.emit (execute f (T.original a)))
select f a = invEq (congEquiv {x = F.install (T.transform f a)}
  {y = F.install (S.emit (execute f (T.original a)))} F.measure)
  (T.repair f a ∙ cong (_· T.original a) (P.computes f) ∙ sym (F.installed-count (execute f (T.original a))))

-- These gates speak about the actual two returned proofs. A yes branch
-- contains a repaired whole resident or a path of projected results. A
-- no branch refutes that kind of evidence. The tests decide inhabitation
-- and leave all higher equality proofs at the original Cubical cut.
module Handoff (f g : P.Program) (a b : T.Offered) where
  s = T.transform f a
  t = T.transform g b
  left = execute f (T.original a)
  right = execute g (T.original b)

  full : left ≡ right → C.Merge.Regrafts s t
  full e = C.Merge.restore s t (T.normalized f a ∙ e ∙ sym (T.normalized g b))

  requires : C.Merge.Regrafts s t → left ≡ right
  requires r = sym (T.normalized f a) ∙ C.Merge.needed s t r ∙ T.normalized g b

  project : G.odd left ≡ G.odd right → C.projected s ≡ C.projected t
  project e = C.Visible.merge s t (cong G.odd (T.normalized f a) ∙ e ∙ sym (cong G.odd (T.normalized g b)))

  project-requires : C.projected s ≡ C.projected t → G.odd left ≡ G.odd right
  project-requires r = sym (cong G.odd (T.normalized f a)) ∙ C.Visible.needed s t r ∙ cong G.odd (T.normalized g b)

module SameReceipt where
  -- One peer, one proof, one first-order clock boundary. One resident
  -- drops the arriving square; the other runs it twice.
  twice = P.then P.incoming P.incoming
  a = T.source (pos 1)
  module M = Handoff P.stay twice a a

  private
    zero? : ℤ → Bool
    zero? (pos zero) = true
    zero? (pos (suc _)) = false
    zero? (negsuc _) = false

    actual-two : M.right ≡ pos 2
    actual-two = cong (execute twice) (T.source-value (pos 1))

  cannot-regraft : C.Merge.Regrafts M.s M.t → ⊥
  cannot-regraft permit = true≢false (cong zero? (M.requires permit ∙ actual-two))

  projected-compatible : C.projected M.s ≡ C.projected M.t
  projected-compatible = M.project (sym (cong G.odd actual-two))
