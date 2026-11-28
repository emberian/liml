{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestAdmission where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import GenerativeTelescope as T
import GenerativeRequestReceiver as R

-- The cut holds two different written keys and precisely one free
-- warrant, issued for the older key. The remote reply is a fourth slot
-- which appears only in the destination and callback.
Keys = L.∅ L.▻ L.key L.▻ L.key
Γ = Keys L.▻ L.ticket
keys : T.Tel Keys
keys = T.snoc (T.snoc T.root T.name) T.name
issued : T.Ty Keys L.ticket
issued = T.reply (L.var (L.vs L.vz))
cut : T.Tel Γ
cut = T.snoc keys issued
valid : T.Valid cut
valid = T.snocV (T.snocV (T.snocV T.rootV T.nameF) T.nameF) (T.replyF (T.var (L.vs L.vz)))

origin sibling : L.Nf Γ L.key
origin = L.atomK (L.head (L.vs (L.vs L.vz)))
sibling = L.atomK (L.head (L.vs L.vz))
warrant : L.Nf Γ L.ticket
warrant = L.atomT (L.head L.vz)

test : (k d : L.Nf Γ L.key) → R.Status
test k d = R.status (R.At.receive cut (R.frame k warrant (L.renNf L.wk d) (L.atomT (L.head L.vz))) valid)

ready : test origin origin ≡ R.ready
ready = refl

warrant-for-another-key : test sibling sibling ≡ R.permit-error
warrant-for-another-key = refl

reply-at-another-destination : test origin sibling ≡ R.callback-error
reply-at-another-destination = refl
