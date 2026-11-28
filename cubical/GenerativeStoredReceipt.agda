{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeStoredReceipt where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeEmbedding as Emb
import GenerativeGroundSelectors as Q

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  private module W = Emb.Model K Ticket Answers using (module D; module I; worlds)

  Total = Σ[ k ∈ K ] Σ Ticket (Answers k)

  -- Read the original declaration, before weakening or normalizing its
  -- key. This is the witness actually deposited at that cut.
  stored : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) → W.I.World (W.worlds T) → L.Var Γ L.ticket → Total
  stored Q.emptyG G.root γ ()
  stored (Q.keyG g) (G.snoc T G.name) γ (L.vs v) = stored g T (fst γ) v
  stored (Q.ticketG g) (G.snoc T (G.reply k)) (γ , u , h) L.vz = W.D.eval k (W.I.env (W.worlds T) γ) , u , h
  stored (Q.ticketG g) (G.snoc T (G.reply k)) γ (L.vs v) = stored g T (fst γ) v
