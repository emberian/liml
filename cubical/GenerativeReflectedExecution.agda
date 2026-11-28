{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedExecution where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeReflectedEnvironment as Rep
import GenerativeReflectedRequest as Code
import GenerativeReflectedWorlds as Worlds
import GenerativeEmbedding as Emb
import ReflectedRequestNaturality as Naturality

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module W = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module Handles; module M; stored-raw; read-model; native; raw; Receipt)
  private module E = Emb.Model K Ticket Answers using (module D)
  private module R = Rep.For Atom Edge using (module N; module R; Fields; chart)
  private module C = Code.For Atom Edge using (Request; cast-grant; compile; module Call)
  private module V = Naturality.For Atom Edge W.read-model using (module M; module P; emitted; natural; cast-value)
  private module Ground = Q.Model K Ticket using (ticket-read; key-read)

  module At {Γ : L.Ctx} (g : Q.Ground Γ) (T : G.Tel Γ) where
    private
      compiled = snd (R.chart (O.lower-layout g T))
      module Env = R.Fields compiled using (address; grant)
      module H = W.Handles g T using (live; whole; address)

    key : (k : L.Term Γ L.key) (γ : W.native T) →
      V.M.val-key (Env.address (Q.key-slot g k)) (fst H.live γ) ≡ E.D.eval k (W.raw T γ)
    key k γ = H.address γ (Q.key-slot g k) ∙ sym (Ground.key-read g k (W.raw T γ))

    module TicketAt (v : L.Var Γ L.ticket) (k : L.Var Γ L.key) (p : O.owner (O.lower-layout g T) v ≡ k) where
      -- This compares entire inhabitants. Its first projection is a raw
      -- ticket. Its second projection may itself have nontrivial paths.
      actual : (γ : W.native T) →
        PathP (λ i → W.Receipt (V.M.val-key (Env.address (p i)) (fst H.live γ)))
          (H.whole γ v) (V.M.val (C.cast-grant compiled v p) (fst H.live γ))
      actual γ i = V.M.val (subst-filler (λ z → R.R.Tm _ (R.R.reply (Env.address z))) p (Env.grant v) i) (fst H.live γ)

    ticket : (k : L.Term Γ L.key) (u : L.Term Γ L.ticket) (p : O.owner (O.lower-layout g T) (Q.ticket-slot g u) ≡ Q.key-slot g k)
      (γ : W.native T) → fst (V.M.val (C.cast-grant compiled (Q.ticket-slot g u) p) (fst H.live γ)) ≡ E.D.eval u (W.raw T γ)
    ticket k u p γ = sym (λ i → fst (TicketAt.actual (Q.ticket-slot g u) (Q.key-slot g k) p γ i)) ∙
      W.stored-raw g T γ (Q.ticket-slot g u) ∙ sym (Ground.ticket-read g u (W.raw T γ))

  module Source {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (valid : G.Valid T) (d : S.Request T) where
    module Written = S.Request d
    module Reflected = C.Request (C.compile g valid d)
    private
      module Own = O.Lower g valid d
      bound = G.snoc T (G.reply Written.key)
      live = W.Handles.live g T
      extended = W.Handles.live (Q.ticketG g) bound

    address : (γ : W.native T) → V.M.val-key Reflected.key (fst live γ) ≡ E.D.eval Written.key (W.raw T γ)
    address = At.key g T Written.key

    permit : (γ : W.native T) → fst (V.M.val Reflected.warrant (fst live γ)) ≡ E.D.eval Written.permit (W.raw T γ)
    permit = At.ticket g T Written.key Written.permit Own.permit-owned

    route : (γ : W.native bound) → V.M.val-key Reflected.destination (fst extended γ) ≡ E.D.eval Written.destination (W.raw bound γ)
    route = At.key (Q.ticketG g) bound Written.destination

    reply : (γ : W.native bound) → fst (V.M.val Reflected.callback (fst extended γ)) ≡ E.D.eval Written.callback (W.raw bound γ)
    reply = At.ticket (Q.ticketG g) bound Written.destination Written.callback Own.callback-owned

  module Dispatch {Ω : R.R.Con} (x : R.R.Key Ω) (d : C.Request Ω) where
    private module Call = C.Call x d
    private module Field = C.Request d

    -- Splicing executes the authorizer in its captured context with the
    -- very warrant read by the original program as its final argument.
    authorized : (adapter : Call.Policy) (γ : V.M.Env Ω) →
      V.M.val (Call.authorize adapter) γ ≡ V.M.Base.resume (V.M.val adapter γ) (γ , V.M.val Field.warrant γ)
    authorized adapter γ = sym (V.cast-value (R.R.ty-id Call.due) _ γ) ∙
      sym (V.cast-value (R.R.project-type Call.due R.R.ident (R.R.inst Field.warrant R.R.ident)) _ γ)

    run : (adapter : Call.Policy) (γ : V.M.Env Ω) →
      V.M.execute (Call.program adapter) γ ≡ V.P.call
        (V.M.val-key Field.key γ , V.M.Base.resume (V.M.val adapter γ) (γ , V.M.val Field.warrant γ) ,
          λ u → V.M.val-key Field.destination (γ , u)) (λ u → V.P.ret (V.M.val Field.callback (γ , u)))
    run adapter γ = V.emitted (Call.dispatch adapter) γ ∙ cong
      (λ grant → V.P.call (V.M.val-key Field.key γ , grant , λ u → V.M.val-key Field.destination (γ , u))
        (λ u → V.P.ret (V.M.val Field.callback (γ , u)))) (authorized adapter γ)

    moved : ∀ {Ψ} (adapter : Call.Policy) (σ : R.R.Sub Ψ Ω) (δ : V.M.Env Ψ) →
      V.M.execute (Call.reindex adapter σ) δ ≡ V.M.execute (Call.program adapter) (V.M.env σ δ)
    moved adapter σ δ = V.emitted (R.N.reindex (Call.dispatch adapter) σ) δ ∙
      V.natural (Call.dispatch adapter) σ δ ∙ sym (V.emitted (Call.dispatch adapter) (V.M.env σ δ))
