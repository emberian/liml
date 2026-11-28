{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCheckpointWarrants where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaDirected as Directed
import GenerativeAnnotation as N
import GenerativeKeyContraction as K
import GenerativeTelescope as G
import GenerativeWireImage as I
import GenerativeKeyCheckpoint as Archive
import GenerativeRequestSource as Source
import GenerativePaidComparison
import GenerativePaidConversion

-- The saved β occurrence determines a path in *any* interpretation of
-- the key sort. Move both the actual permit and a separately arriving
-- proof along that path before comparing the two callback executions.
module Model {ℓ} (Key Ticket : Type ℓ) (E : Key → Ticket → Type ℓ) where
  private module Compare = GenerativePaidComparison.Model Key Ticket E
  private module Proven = GenerativePaidConversion.Model Key Ticket E
  module W = Compare.W
  module D = Compare.D

  module Witness {im} (o : I.Origin im) (u : N.ExprCode (I.Image.spine im) L.key)
    (d : Directed.Step (N.term (Archive.original-key o)) (N.term u)) (ρ : D.Env (I.Image.spine im))
    (η : W.WEnv (Archive.Endpoint.T o u d) ρ) where
    private
      module P = Archive.Endpoint o u d
      module Original = Source.Request P.original
      module Residual = Source.Request P.source
      valid = I.Origin.valid o
    key-line : D.eval Original.key ρ ≡ D.eval Residual.key ρ
    key-line = D.sound P.direct-key ρ

    sent : PathP (λ i → E (key-line i) (D.eval Original.permit ρ))
      (W.evalW Original.permit-typed ρ η) (W.evalW Residual.permit-typed ρ η)
    sent = transport-filler (λ i → E (key-line i) (D.eval Original.permit ρ)) (W.evalW Original.permit-typed ρ η)

    module Return (a : Ticket) (old : E (key-line i0) a) (fresh : E (key-line i1) a)
      (arrives : PathP (λ i → E (key-line i) a) old fresh) where
      private
        δ = D.extend ρ a
        before = W.extendW {s = P.T} {A = G.reply Original.key} {ρ = ρ} {x = a} η old
        after = W.extendW {s = P.T} {A = G.reply Residual.key} {ρ = ρ} {x = a} η fresh
      output : W.evalW Original.callback-typed δ before ≡ W.evalW Residual.callback-typed δ after
      output = Proven.agreement (G.snocV valid (G.replyF Original.key-typed))
        (G.snocV valid (G.replyF Residual.key-typed)) (G.eq-reply L.eq-refl) L.eq-refl
        Original.callback-typed Residual.callback-typed δ before after
        (Compare.S.bind-slots (Compare.S.same-slots P.T ρ η) (G.eq-reply P.direct-key) a arrives)

  module At {im path} (s : Archive.Paused im path) (ρ : D.Env (I.Image.spine im))
    (η : W.WEnv (Archive.Saved.T s) ρ) where
    open Witness (Archive.Paused.origin s) (Archive.Paused.residual s)
      (K.directed (Archive.Paused.edge s)) ρ η public
