{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePinnedPacket where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Bool using (Bool; false; not; notnot; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeEmbedding
import ExternalCutRealization
import TwoPort as Ports

Ticket = Unit* {ℓ-suc ℓ-zero}
Address : Ports.TwoPort → Type₁
Address k = Lift {j = ℓ-suc ℓ-zero} (Ports.Address k)
module B = GenerativeEmbedding.Model Ports.TwoPort Ticket (λ k _ → Address k)
module I = B.I
module D = I.D
module X = ExternalCutRealization.Model Ports.TwoPort Ticket

-- The second declaration needs an address warrant for the first. The
-- resident returns both variables in a dependent packet. Every part of
-- that formation and the returning term is written in the generative syntax.
Keys = G.snoc G.root G.name
S = G.snoc Keys (G.reply (L.var L.vz))
ok : G.Valid S
ok = G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))

Γ = L.∅ L.▻ L.key L.▻ L.ticket
Payload : G.Ty Γ (L.key L.⊗ L.ticket)
Payload = G.sigma G.name (G.reply (L.var L.vz))

body : L.Term Γ (L.key L.⊗ L.ticket)
body = L.pairT (L.var (L.vs L.vz)) (L.var L.vz)

derivation : G.Has S Payload body
derivation = G.pair (G.replyF (G.var L.vz)) (G.var (L.vs L.vz)) (G.var L.vz)

U = B.worlds S
A : I.Family U (L.key L.⊗ L.ticket)
A = B.family U Payload
module Source = X.N.At {a = L.key L.⊗ L.ticket} U A

origin : I.World U
origin = (tt* , Ports.standard , tt*) , tt* , lift false

env : Ports.TwoPort → D.Env Γ
env k = D.extend (D.extend (I.env (B.worlds G.root) tt*) k) tt*

Ω : I.Context Γ
Ω = I.context Unit* (λ _ → env Ports.standard)

Clock = Ports.standard ≡ Ports.standard

-- Both maps select precisely the same source world and have identical
-- written syntax. Their allowed paths of raw environments may differ.
receipt : Clock → X.AtCut U Ω L.idS
receipt p _ = origin , (λ i → env (p (~ i)))

install : Clock → I.Map U Ω
install p = X.realize {U = U} {Ω = Ω} {σ = L.idS} (receipt p)

same-binding : (p q : Clock) → X.Pin.binding U Ω (install p) ≡ X.Pin.binding U Ω (install q)
same-binding p q = refl

module Loaded = X.N.At {a = L.key L.⊗ L.ticket} Ω (I.pull {a = L.key L.⊗ L.ticket} (install refl) A)
abstract
  authored-warrant : Source.Proof body
  authored-warrant = fst (B.authored ok derivation)

raw : Source.Raw
raw = body , authored-warrant

