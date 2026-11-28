{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceReceipt where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q

Wire : Type → L.Ctx → Type
Wire Addr = Q.Steps Q.result-arity (A.Frame Addr)

archive : ∀ {Addr Γ} {s : G.Tel Γ} → Q.Source Addr s → Wire Addr Γ
archive (Q.finish f) = Q.finish (A.archive f)
archive (Q.followed f t) = Q.followed (A.archive f) (archive t)

Receipt : ∀ {Addr Γ} (s : G.Tel Γ) → Wire Addr Γ → Type
Receipt s (Q.finish f) = A.Receiver.Receipt s f
Receipt s (Q.followed f t) = A.Receiver.Receipt s f × Receipt (Q.output s) t

-- The receiver checks even suspended turns using the output telescope.
-- It need not predict which destination the preceding request will select.
receive : ∀ {Addr Γ} {s : G.Tel Γ} → G.Valid s → (w : Wire Addr Γ) → Dec (Receipt s w)
receive {s = s} v (Q.finish f) = A.Receiver.receive s f v
receive {s = s} v (Q.followed f t) with A.Receiver.receive s f v
... | no reject = no (λ r → reject (fst r))
... | yes paid with receive {s = Q.output s} (Q.output-valid v) t
...   | no reject = no (λ r → reject (snd r))
...   | yes rest = yes (paid , rest)

reopen : ∀ {Addr Γ} (s : G.Tel Γ) (w : Wire Addr Γ) → Receipt s w → Q.Source Addr s
reopen s (Q.finish f) ok = Q.finish (A.Receiver.reopen s f ok)
reopen s (Q.followed f t) (ok , more) =
  Q.followed (A.Receiver.reopen s f ok) (reopen (Q.output s) t more)

complete : ∀ {Addr Γ} {s : G.Tel Γ} → G.Valid s → (p : Q.Source Addr s) → Receipt s (archive p)
complete v (Q.finish f) = A.archive-admits v f
complete v (Q.followed f t) = A.archive-admits v f , complete (Q.output-valid v) t
