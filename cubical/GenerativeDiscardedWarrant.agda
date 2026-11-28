{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDiscardedWarrant where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false; false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt; tt*)
import PureLambdaNormal as L
import GenerativeTelescope as S
import GenerativeWarrantSupport as Support
import GenerativeWarrants

-- A pure resident returns its captured key and ignores a reply supplied
-- to its lambda. The key and ticket still have raw values. There is no
-- warrant at any ticket in this model.
private
  module W = GenerativeWarrants.Model Unit Unit (λ _ _ → ⊥)
  module Stored = Support.Model Unit Unit (λ _ _ → ⊥)

keys = S.snoc S.root S.name
scope = S.snoc keys (S.reply (L.var L.vz))
valid : S.Valid scope
valid = S.snocV (S.snocV S.rootV S.nameF) (S.replyF (S.var L.vz))

t : L.Term ((L.∅ L.▻ L.key) L.▻ L.ticket) L.key
t = L.app (L.lam (L.var (L.vs (L.vs L.vz)))) (L.var L.vz)

written : S.Has scope S.name t
written = S.app S.nameF (S.lam (S.replyF (S.var (L.vs L.vz))) (S.var (L.vs (L.vs L.vz)))) (S.var L.vz)

ρ : W.D.Env ((L.∅ L.▻ L.key) L.▻ L.ticket)
ρ = W.D.extend (W.D.extend (W.B.I.env (W.B.worlds S.root) tt*) tt) tt

source-reads-ticket : Support.uses t L.vz ≡ true
source-reads-ticket = refl

normal-drops-ticket : Support.uses (L.embed (L.nf t)) L.vz ≡ false
normal-drops-ticket = refl

no-telescope : W.WEnv scope ρ → ⊥
no-telescope η = η L.vz

no-source-payment : Stored.Sparse scope t ρ → ⊥
no-source-payment pay = pay L.vz source-reads-ticket

kept : Stored.Sparse scope (L.embed (L.nf t)) ρ
kept L.vz impossible = Empty.rec (false≢true impossible)
kept (L.vs L.vz) _ = tt*
kept (L.vs (L.vs ())) _

result : W.B.El S.name ρ (W.D.eval (L.embed (L.nf t)) ρ)
result = Stored.replay valid written ρ kept
