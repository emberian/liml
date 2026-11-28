{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundOwnership where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaNormal as L
import PureLambdaDiscrete as Num
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeNormalInversion as Inv
import GenerativeReadback as Read
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q

-- A ticket row names a key binder in its OWN prefix. A later key can
-- have the same physical address without becoming the ticket's owner.
data Layout : L.Ctx → Type where
  root : Layout L.∅
  key : ∀ {Γ} → Layout Γ → Layout (Γ L.▻ L.key)
  ticket : ∀ {Γ} → Layout Γ → L.Var Γ L.key → Layout (Γ L.▻ L.ticket)

lower-layout : ∀ {Γ} → Q.Ground Γ → G.Tel Γ → Layout Γ
lower-layout Q.emptyG G.root = root
lower-layout (Q.keyG g) (G.snoc t G.name) = key (lower-layout g t)
lower-layout (Q.ticketG g) (G.snoc t (G.reply k)) = ticket (lower-layout g t) (Q.key-slot g k)

owner : ∀ {Γ} → Layout Γ → L.Var Γ L.ticket → L.Var Γ L.key
owner root ()
owner (key t) (L.vs v) = L.vs (owner t v)
owner (ticket t k) L.vz = L.vs k
owner (ticket t k) (L.vs v) = L.vs (owner t v)

-- At a completely loaded cut this is the evidence required by the actual
-- declared variable, up to a GENERATED type conversion in the source.
lookup-owner : ∀ {Γ} (g : Q.Ground Γ) (t : G.Tel Γ) (v : L.Var Γ L.ticket) →
  G.lookup t v G.≅ G.reply (L.var (owner (lower-layout g t) v))
lookup-owner Q.emptyG G.root ()
lookup-owner (Q.keyG g) (G.snoc t G.name) (L.vs v) = C.ren-eq L.wk (lookup-owner g t v)
lookup-owner (Q.ticketG g) (G.snoc t (G.reply k)) L.vz = C.ren-eq L.wk (G.eq-reply (Q.key-eq g k))
lookup-owner (Q.ticketG g) (G.snoc t (G.reply k)) (L.vs v) = C.ren-eq L.wk (lookup-owner g t v)

private
  on-keys : ∀ {Γ} {k l : L.Term Γ L.key} → G.reply k G.≅ G.reply l → k L.≈ l
  on-keys (G.eq-reply e) = e

licensed : ∀ {Γ} (g : Q.Ground Γ) {t : G.Tel Γ} (valid : G.Valid t)
  {k : L.Term Γ L.key} {u : L.Term Γ L.ticket} → G.Has t (G.reply k) u →
  owner (lower-layout g t) (Q.ticket-slot g u) ≡ Q.key-slot g k
licensed g {t} valid {k} {u} proof =
  Q.key-unique _ _ (L.eq-trans (on-keys (C.eq-trans (C.eq-sym (lookup-owner g t v))
    (Inv.principal (L.head v) slot))) (Q.key-eq g k))
  where
  v = Q.ticket-slot g u
  slot : G.Has t (G.reply k) (L.var v)
  slot = subst (G.Has t (G.reply k)) (Q.ticket-normal g u) (Read.readback valid proof)

module Lower {Γ} (g : Q.Ground Γ) {t : G.Tel Γ} (valid : G.Valid t) (req : S.Request t) where
  private module Src = S.Request req
  private module Out = Q.Slots (Q.lower g req)
  shape = lower-layout g t
  extended = ticket shape Out.key

  permit-owned : owner shape Out.permit ≡ Out.key
  permit-owned = licensed g valid Src.permit-typed

  callback-owned : owner extended Out.callback ≡ Out.destination
  callback-owned = licensed (Q.ticketG g) (G.snocV valid (G.replyF Src.key-typed)) Src.callback-typed

  owned-words : (Num.varIndex (owner shape Out.permit) ≡ Num.varIndex Out.key) ×
    (Num.varIndex (owner extended Out.callback) ≡ Num.varIndex Out.destination)
  owned-words = cong Num.varIndex permit-owned , cong Num.varIndex callback-owned
