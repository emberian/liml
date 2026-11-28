{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceNormalization where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaSoundness as N
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationArchive as A
import GenerativeObservationAlignment as Align
import GenerativeObservationSequence as Q
import GenerativeSequenceRun
import GenerativeSequenceReceipt as Receipt

-- Any receipt for the normal wire induces an edit of the entire old
-- source tree. Its reopened branch can live in a differently presented
-- telescope because the request key above its reply binder normalized.
operand : ∀ {Γ} {s u : G.Tel Γ} (p : S.Operand s) (r : A.At.InputOK u (A.quoteInput p)) →
  Align.OperandEdit p (A.At.openInput u (A.quoteInput p) r)
operand (S.pay k t _ _) r = Align.operands (N.normalizes k) (N.normalizes t)

tree : ∀ {Addr Γ} {s u : G.Tel Γ} (r : S.Route Addr s) (h : A.At.TreeOK u (A.quoteTree r)) →
  Align.TreeEdit r (A.At.openTree u (A.quoteTree r) h)
tree {u = u} (S.send p) h = Align.send (operand {u = u} p h)
tree {u = u} (S.inspect a p l r) (h , x , y) =
  Align.inspect refl (operand {u = u} p h) (tree {u = u} l x) (tree {u = u} r y)

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module B = Align.Model Addr K T Answers using (module C; module M; module Edits; module Env)
  private module Seq = GenerativeSequenceRun.Model Addr K T Answers using (Environment; supply; module Installed)

  module Installed (compare : B.C.Comparison) (table : B.M.Installation) where
    private module Edit = B.Edits.Installed compare table using (start)
    private module R = Seq.Installed table using (run; head; module P)

    one : ∀ {Γ} {s : G.Tel Γ} → G.Valid s → (f : S.Frame Addr s) (h : A.Receiver.Receipt s (A.archive f)) →
      (e : Seq.Environment s) (c : K) → R.head f e c ≡ R.head (A.Receiver.reopen s (A.archive f) h) e c
    one {s = s} V (S.ask p route) (h , t) (ρ , η) c = Edit.start V V
      (operand {u = s} p h) (tree {u = A.Receiver.Next s (A.archive (S.ask p route))} route t)
      ρ η η (B.Env.same-slots s ρ η) (refl {x = c})

    -- Equality of open machines covers arbitrary future replies,
    -- queries of the paid evidence, and all remaining authored turns.
    same : ∀ {Γ} {s : G.Tel Γ} → G.Valid s → (x : Q.Source Addr s)
      (h : Receipt.Receipt s (Receipt.archive x)) (e : Seq.Environment s) (c : K) →
      R.run x e c ≡ R.run (Receipt.reopen s (Receipt.archive x) h) e c
    same V (Q.finish f) h e c = one V f h e c
    same {s = s} V (Q.followed f t) (h , r) e c i = R.P.bind (one V f h e c i)
      (λ k p → same (Q.output-valid V) t r (Seq.supply s e p) k i)
