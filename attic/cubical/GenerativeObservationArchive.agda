{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationArchive where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaNormal as L
import PureLambdaSoundness as N
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeReadback as Read
import GenerativeNormalCheck as Check
import GenerativeObservationSource as S

private variable
  Γ : L.Ctx
  Addr : Type

record Input (Γ : L.Ctx) : Type where
  constructor pair
  field
    key : L.Nf Γ L.key
    ticket : L.Nf Γ L.ticket

open S using (send; inspect)

Tree : Type → L.Ctx → Type
Tree Addr Γ = S.Instructions Addr (Input Γ)

record Frame (Addr : Type) (Γ : L.Ctx) : Type where
  constructor ask
  field
    head : Input Γ
    after : Tree Addr (Γ L.▻ L.ticket)

-- The address type is the receiver's agreed method vocabulary. The
-- image stores finite method instructions and arity-normal operands.
-- It contains no warrant witness, installation, or inspection function.
quoteInput : {s : G.Tel Γ} → S.Operand s → Input Γ
quoteInput (S.pay k u _ _) = pair (L.nf k) (L.nf u)

quoteTree : {s : G.Tel Γ} → S.Route Addr s → Tree Addr Γ
quoteTree = S.map-operands quoteInput

archive : {s : G.Tel Γ} → S.Frame Addr s → Frame Addr Γ
archive (S.ask x t) = ask (quoteInput x) (quoteTree t)

module At (s : G.Tel Γ) where
  InputOK : Input Γ → Type
  InputOK (pair k u) = G.Has s G.name (L.embed k) × G.Has s (G.reply (L.embed k)) (L.embed u)

  TreeOK : Tree Addr Γ → Type
  TreeOK (send p) = InputOK p
  TreeOK (inspect _ p t f) = InputOK p × (TreeOK t × TreeOK f)

  checkInput : G.Valid s → (p : Input Γ) → Dec (InputOK p)
  checkInput w (pair k u) with Check.check w G.nameF k
  ... | no deny = no (λ h → deny (fst h))
  ... | yes kd with Check.check w (G.replyF kd) u
  ...   | no deny = no (λ h → deny (snd h))
  ...   | yes ud = yes (kd , ud)

  checkTree : G.Valid s → (p : Tree Addr Γ) → Dec (TreeOK p)
  checkTree w (send p) = checkInput w p
  checkTree w (inspect a p l r) with checkInput w p
  ... | no deny = no (λ h → deny (fst h))
  ... | yes paid with checkTree w l
  ...   | no deny = no (λ h → deny (h .snd .fst))
  ...   | yes yesTree with checkTree w r
  ...     | no deny = no (λ h → deny (h .snd .snd))
  ...     | yes noTree = yes (paid , yesTree , noTree)

  openInput : (p : Input Γ) → InputOK p → S.Operand s
  openInput (pair k u) (kd , ud) = S.pay (L.embed k) (L.embed u) kd ud

  openTree : (p : Tree Addr Γ) → TreeOK p → S.Route Addr s
  openTree (send p) h = S.send (openInput p h)
  openTree (inspect a p l r) (h , x , y) =
    S.inspect a (openInput p h) (openTree l x) (openTree r y)

-- Record the actual derivations that pay for the emitted data. In
-- particular the incoming binder now refers to the normalized head key.
completeInput : {s u : G.Tel Γ} → G.Valid s → s C.≋ u → G.Valid u →
  (p : S.Operand s) → At.InputOK u (quoteInput p)
completeInput V scope W (S.pay k t kd td) = key , paid
  where
  key = Read.readback W (C.retelescopeHas V scope kd)
  paid = G.conv (G.eq-reply (N.normalizes k)) (G.replyF key)
    (Read.readback W (C.retelescopeHas V scope td))

completeTree : {s u : G.Tel Γ} → G.Valid s → s C.≋ u → G.Valid u →
  (r : S.Route Addr s) → At.TreeOK u (quoteTree r)
completeTree V scope W (S.send p) = completeInput V scope W p
completeTree V scope W (S.inspect a p l r) =
  completeInput V scope W p , completeTree V scope W l , completeTree V scope W r

module Receiver (s : G.Tel Γ) (f : Frame Addr Γ) where
  open Frame f
  Next = G.snoc s (G.reply (L.embed (Input.key head)))
  Receipt = At.InputOK s head × At.TreeOK Next after

  receive : G.Valid s → Dec Receipt
  receive w with At.checkInput s w head
  ... | no deny = no (λ h → deny (fst h))
  ... | yes h with At.checkTree Next (G.snocV w (G.replyF (fst h))) after
  ...   | no deny = no (λ h → deny (snd h))
  ...   | yes t = yes (h , t)

  reopen : Receipt → S.Frame Addr s
  reopen (h , r) = S.ask (At.openInput s head h) (At.openTree Next after r)

archive-admits : {s : G.Tel Γ} → G.Valid s → (f : S.Frame Addr s) → Receiver.Receipt s (archive f)
archive-admits {s = s} V (S.ask x r) = paid , completeTree before rebind after r
  where
  paid = completeInput V (C.ctx-refl s) V x
  before = G.snocV V (G.replyF (S.Operand.key-typed x))
  rebind = C.same-snoc (C.ctx-refl s) (G.eq-reply (N.normalizes (S.Operand.key x)))
  after = G.snocV V (G.replyF (fst paid))
