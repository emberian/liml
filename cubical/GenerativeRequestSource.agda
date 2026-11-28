{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestSource where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeReadback as Read
import PureLambdaNormal as L
import PureLambdaSoundness as N

-- The warrant is local to the written key. The continuation's result
-- belongs to the destination it selected with the received reply in scope.
record Request {Γ} (T : G.Tel Γ) : Type where
  constructor ask
  field
    key : L.Term Γ L.key
    permit : L.Term Γ L.ticket
    key-typed : G.Has T G.name key
    permit-typed : G.Has T (G.reply key) permit

  receiving = G.snoc T (G.reply key)

  field
    destination : L.Term (Γ L.▻ L.ticket) L.key
    callback : L.Term (Γ L.▻ L.ticket) L.ticket
    destination-typed : G.Has receiving G.name destination
    callback-typed : G.Has receiving (G.reply destination) callback

normal : ∀ {Γ a} → L.Term Γ a → L.Term Γ a
normal t = L.embed (L.nf t)

module Readback {Γ} {T : G.Tel Γ} (valid : G.Valid T) (f : Request T) where
  open Request f

  normalized-key : G.Has T G.name (normal key)
  normalized-key = Read.readback valid key-typed

  Next = G.snoc T (G.reply (normal key))

  -- The newest incoming variable has the converted reply type. The map
  -- back to the original binder is licensed by the *written* key equation.
  rebind : receiving C.≋ Next
  rebind = C.same-snoc (C.ctx-refl T) (G.eq-reply (N.normalizes key))

  in-new-scope : ∀ {a} {B : G.Ty (Γ L.▻ L.ticket) a} {u} → G.Has receiving B u → G.Has Next B u
  in-new-scope = C.retelescopeHas (G.snocV valid (G.replyF key-typed)) rebind

  new-scope-valid : G.Valid Next
  new-scope-valid = G.snocV valid (G.replyF normalized-key)

  normalized-destination : G.Has Next G.name (normal destination)
  normalized-destination = Read.readback new-scope-valid (in-new-scope destination-typed)

  emit : Request T
  emit = ask (normal key) (normal permit) normalized-key
    (G.conv (G.eq-reply (N.normalizes key)) (G.replyF normalized-key) (Read.readback valid permit-typed))
    (normal destination) (normal callback) normalized-destination
    (G.conv (G.eq-reply (N.normalizes destination)) (G.replyF normalized-destination)
      (Read.readback new-scope-valid (in-new-scope callback-typed)))
