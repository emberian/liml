{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffScript where

import GenerativeRequestSource as S
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Sub
import PureLambdaNormal as L

-- Project the name and warrant from a genuinely dependent packet.
-- The callback receives its own warrant, independently of the sent one.
Keys = G.snoc G.root G.name
Scope = G.snoc Keys (G.reply (L.var L.vz))
valid : G.Valid Scope
valid = G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))
Γ = L.∅ L.▻ L.key L.▻ L.ticket

address : L.Term Γ L.key
address = L.var (L.vs L.vz)
permit : L.Term Γ L.ticket
permit = L.var L.vz
pair = L.pairT address permit
packet : G.Has Scope (G.sigma G.name (G.reply (L.var L.vz))) pair
packet = G.pair (G.replyF (G.var L.vz)) (G.var (L.vs L.vz)) (G.var L.vz)
project : G.Has Scope G.name (L.firstT pair)
project = G.first G.nameF packet

script : S.Request Scope
script = S.ask (L.firstT pair) (L.secondT pair) project
  (G.second G.nameF (G.replyF (G.var L.vz)) packet)
  (L.rename L.wk (L.firstT pair)) (L.var L.vz) (Sub.weaken project) (G.var L.vz)
