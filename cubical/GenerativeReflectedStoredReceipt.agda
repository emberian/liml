{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedStoredReceipt where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeStoredReceipt as Stored
import GenerativeReflectedEnvironment as Rep
import GenerativeReflectedRequest as Code
import GenerativeReflectedExecution as Execution
import GenerativeReflectedWorlds as Worlds
import ReflectedRequestNaturality

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module W = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module Handles; module M; module Next; build; native; raw; read-model)
  private module F = Rep.For Atom Edge using (Fields; module R; chart)
  private module C = Code.For Atom Edge using (cast-grant)
  private module N = ReflectedRequestNaturality.For Atom Edge W.read-model using (cast-value; ticket-value)
  private module Run = Execution.Model Atom Edge K Ticket Answers policy point edge using (module At)
  private module Store = Stored.Model K Ticket Answers using (stored; Total)

  loaded : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) → W.native T → L.Var Γ L.ticket → Store.Total
  loaded g T γ v = W.M.val-key (F.Fields.address e (O.owner s v)) (fst (W.Handles.live g T) γ) , W.Handles.whole g T γ v
    where
    s = O.lower-layout g T
    e = snd (F.chart s)

  -- Recursing down the genuine source ancestry reaches the literal
  -- deposited receipt. When the key was computed by a redex, its
  -- witness travels along that precise key path as the chart is loaded.
  preserves : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) (γ : W.native T) (v : L.Var Γ L.ticket) →
    Store.stored g T γ v ≡ loaded g T γ v
  preserves Q.emptyG G.root γ ()
  preserves (Q.keyG g) (G.snoc T G.name) γ (L.vs v) =
    preserves g T (fst γ) v ∙ cong (λ t → _ , t) (sym (N.ticket-value _ F.R.drop-name _ (fst (W.Handles.live (Q.keyG g) (G.snoc T G.name)) γ)))
  preserves (Q.ticketG g) (G.snoc T (G.reply k)) (γ , u , h) L.vz = actual ∙ cast
    where
    key-path = W.Next.name-path g T (W.build g T) k γ
    fresh = fst (W.Handles.live (Q.ticketG g) (G.snoc T (G.reply k))) (γ , u , h)
    actual : Path Store.Total (_ , u , h) (key-path i1 , snd fresh)
    actual i = key-path i , u , subst-filler (λ z → Answers z u) key-path h i
    cast : Path Store.Total (key-path i1 , snd fresh) (loaded (Q.ticketG g) (G.snoc T (G.reply k)) (γ , u , h) L.vz)
    cast = cong (λ t → _ , t) (N.cast-value (F.R.reply-pull _ F.R.drop) F.R.var fresh)
  preserves (Q.ticketG g) (G.snoc T (G.reply k)) γ (L.vs v) =
    preserves g T (fst γ) v ∙ cong (λ t → _ , t) (sym (N.ticket-value _ F.R.drop _ (fst (W.Handles.live (Q.ticketG g) (G.snoc T (G.reply k))) γ)))

  module At {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) where
    private
      s = O.lower-layout g T
      e = snd (F.chart s)
      live = fst (W.Handles.live g T)

    -- A ticket from any one of the four compiled operands may be cast
    -- from its declared owner to its requested key. This identifies its
    -- entire target receipt, through that cast, with its original cell.
    selected : (v : L.Var Γ L.ticket) (k : L.Var Γ L.key) (p : O.owner s v ≡ k) (γ : W.native T) →
      Store.stored g T γ v ≡ (W.M.val-key (F.Fields.address e k) (live γ) , W.M.val (C.cast-grant e v p) (live γ))
    selected v k p γ = preserves g T γ v ∙ λ i →
      W.M.val-key (F.Fields.address e (p i)) (live γ) , Run.At.TicketAt.actual g T v k p γ i
