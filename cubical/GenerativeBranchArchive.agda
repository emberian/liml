{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaNormal as L
import PureLambdaSoundness as N
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeObservationSource as O
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeBranchSyntax as Syntax
import GenerativeBranchSource as S

private variable
  Γ : L.Ctx
  Addr : Type

module Normal (Addr : Type) = Syntax.Syntax L.Ctx A.Input
  (λ Γ _ → A.Input (Γ L.▻ L.ticket)) Q.result-arity Addr

Block = Normal.Block
Ways = Normal.Ways
open Normal using (demand; finish; follow; inspect) public

incoming : (s : G.Tel Γ) → A.Input Γ → G.Tel (Γ L.▻ L.ticket)
incoming s p = G.snoc s (G.reply (L.embed (A.Input.key p)))

mutual
  archive : {s : G.Tel Γ} → S.Block Addr s → Block Addr Γ
  archive (S.demand p r) = demand (A.quoteInput p) (quoteWays r)

  quoteWays : {s : G.Tel Γ} {p : O.Operand s} → S.Ways Addr s p → Ways Addr Γ (A.quoteInput p)
  quoteWays (S.finish d) = finish (A.quoteInput d)
  quoteWays (S.follow d t) = follow (A.quoteInput d) (archive t)
  quoteWays (S.inspect a d y n) = inspect a (A.quoteInput d) (quoteWays y) (quoteWays n)

-- A decision may make a whole demand unreachable at execution time.
-- Receiving the source checks both of its continuations at their exact
-- telescopes, including the new name and ticket after each follow.
mutual
  Receipt : (s : G.Tel Γ) → Block Addr Γ → Type
  Receipt s (demand p r) = A.At.InputOK s p × WayReceipt s r

  WayReceipt : (s : G.Tel Γ) {p : A.Input Γ} → Ways Addr Γ p → Type
  WayReceipt s {p} (finish d) = A.At.InputOK (incoming s p) d
  WayReceipt s {p} (follow d t) = A.At.InputOK (incoming s p) d × Receipt (Q.output s) t
  WayReceipt s {p} (inspect a d y n) =
    A.At.InputOK (incoming s p) d × (WayReceipt s y × WayReceipt s n)

private
  both : ∀ {P Q : Type} → Dec P → Dec Q → Dec (P × Q)
  both (no reject) _ = no (λ h → reject (fst h))
  both (yes p) (no reject) = no (λ h → reject (snd h))
  both (yes p) (yes q) = yes (p , q)

mutual
  receive : {s : G.Tel Γ} → G.Valid s → (b : Block Addr Γ) → Dec (Receipt s b)
  receive {s = s} v (demand p r) with A.At.checkInput s v p
  ... | no reject = no (λ h → reject (fst h))
  ... | yes paid = both (yes paid) (checkWays v (G.snocV v (G.replyF (fst paid))) r)

  checkWays : {s : G.Tel Γ} {p : A.Input Γ} → G.Valid s → G.Valid (incoming s p) →
    (r : Ways Addr Γ p) → Dec (WayReceipt s r)
  checkWays {s = s} {p} v v′ (finish d) = A.At.checkInput (incoming s p) v′ d
  checkWays {s = s} {p} v v′ (follow d t) =
    both (A.At.checkInput (incoming s p) v′ d) (receive (Q.output-valid v) t)
  checkWays {s = s} {p} v v′ (inspect a d y n) =
    both (A.At.checkInput (incoming s p) v′ d) (both (checkWays v v′ y) (checkWays v v′ n))

mutual
  reopen : (s : G.Tel Γ) (b : Block Addr Γ) → Receipt s b → S.Block Addr s
  reopen s (demand p r) (h , t) = S.demand (A.At.openInput s p h) (openWays s r h t)

  openWays : (s : G.Tel Γ) {p : A.Input Γ} (r : Ways Addr Γ p) (h : A.At.InputOK s p) →
    WayReceipt s r → S.Ways Addr s (A.At.openInput s p h)
  openWays s {p} (finish d) h g = S.finish (A.At.openInput (incoming s p) d g)
  openWays s {p} (follow d t) h (g , ok) = S.follow (A.At.openInput (incoming s p) d g) (reopen (Q.output s) t ok)
  openWays s {p} (inspect a d y n) h (g , l , r) =
    S.inspect a (A.At.openInput (incoming s p) d g) (openWays s y h l) (openWays s n h r)

mutual
  complete : {s : G.Tel Γ} → G.Valid s → (b : S.Block Addr s) → Receipt s (archive b)
  complete {s = s} v (S.demand p r) = h , completeWays v r h
    where h = A.completeInput v (C.ctx-refl s) v p

  completeWays : {s : G.Tel Γ} {p : O.Operand s} → G.Valid s → (r : S.Ways Addr s p) →
    A.At.InputOK s (A.quoteInput p) → WayReceipt s (quoteWays r)
  completeWays {s = s} {p} v (S.finish d) h = completeLeaf v p d h
  completeWays {s = s} {p} v (S.follow d b) h = completeLeaf v p d h , complete (Q.output-valid v) b
  completeWays {s = s} {p} v (S.inspect a d y n) h = completeLeaf v p d h , completeWays v y h , completeWays v n h

  private
    completeLeaf : {s : G.Tel Γ} (v : G.Valid s) (p : O.Operand s) (d : O.Operand (S.reply-scope s p)) →
      A.At.InputOK s (A.quoteInput p) → A.At.InputOK (incoming s (A.quoteInput p)) (A.quoteInput d)
    completeLeaf {s = s} v p d h = A.completeInput
      (G.snocV v (G.replyF (O.Operand.key-typed p)))
      (C.same-snoc (C.ctx-refl s) (G.eq-reply (N.normalizes (O.Operand.key p))))
      (G.snocV v (G.replyF (fst h))) d
