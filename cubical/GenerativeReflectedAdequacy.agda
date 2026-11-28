{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedAdequacy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeRequestSource as Source
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeAuthoredStoredReceipt as Author
import GenerativeReflectedEnvironment as Env
import GenerativeReflectedStoredReceipt as Storage
import GenerativeReflectedWorlds as Worlds
import GenerativeReflectedRequest as Code
import GenerativeReflectedExecution as Execution
import ReflectedRequestNaturality as Natural

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module W = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module M; module Handles; module Next; build; native; raw; Receipt; read-model)
  private module A = Author.Model K Ticket Answers using (module E; authored-stored)
  private module Store = Storage.Model Atom Edge K Ticket Answers policy point edge using (module At)
  private module R = Env.For Atom Edge using (module R; Fields; chart)
  private module C = Code.For Atom Edge using (Request; compile; cast-grant; module Call)
  private module Eval = Natural.For Atom Edge W.read-model using (module M; module P)
  private module Replay = Execution.Model Atom Edge K Ticket Answers policy point edge using (module Dispatch)

  Total = Σ K W.Receipt

  native : ∀ {Γ} {T : G.Tel Γ} (V : G.Valid T) {k u} → G.Has T (G.reply k) u → W.native T → Total
  native {T = T} V {k} {u} d γ = A.E.I.D.eval k (W.raw T γ) , A.E.I.D.eval u (W.raw T γ) , fst (A.E.authored V d) γ

  -- The displayed component is the actual receipt given by the original
  -- selected typing derivation. It can carry arbitrary higher structure.
  abstract
    compare : ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) {k u} (d : G.Has T (G.reply k) u) (γ : W.native T) →
      let s = O.lower-layout g T
          e = snd (R.chart s)
          δ = fst (W.Handles.live g T) γ
          slot = Q.ticket-slot g u
          owned = O.licensed g V d
      in native V d γ ≡ (W.M.val-key (R.Fields.address e (Q.key-slot g k)) δ ,
        W.M.val (C.cast-grant e slot owned) δ)
    compare g {T} V {k} {u} d γ = A.authored-stored g V d γ ∙ Store.At.selected g T
      (Q.ticket-slot g u) (Q.key-slot g k) (O.licensed g V d) γ

  module At {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) (d : Source.Request T) (γ : W.native T) where
    private module S = Source.Request d
    private module F = C.Request (C.compile g V d)
    δ = fst (W.Handles.live g T) γ
    bound = G.snoc T (G.reply S.key)
    granted = G.snocV V (G.replyF S.key-typed)

    -- The key, raw operand and witness travel along one path.
    warrant : native V S.permit-typed γ ≡ (W.M.val-key F.key δ , W.M.val F.warrant δ)
    warrant = compare g V S.permit-typed γ

    arriving = W.Next.repack g T (W.build g T) S.key γ
    restore : W.Receipt (W.M.val-key F.key δ) → W.native bound
    restore t = γ , invEq arriving t

    returned : W.M.Env (fst (R.chart (O.lower-layout (Q.ticketG g) bound))) → Total
    returned z = W.M.val-key F.destination z , W.M.val F.callback z

    -- Quantified over every actual arrival, even a new value not selected
    -- by the old request. The inverse chart preserves its displayed proof.
    callback : (t : W.Receipt (W.M.val-key F.key δ)) →
      native granted S.callback-typed (restore t) ≡ returned (δ , t)
    callback t = compare (Q.ticketG g) granted S.callback-typed (restore t) ∙
      cong (λ u → returned (δ , u)) (secEq arriving t)


    native-permit = native V S.permit-typed γ
    grant-key : fst native-permit ≡ W.M.val-key F.key δ
    grant-key = cong fst warrant
    carried : W.Receipt (W.M.val-key F.key δ)
    carried = subst W.Receipt grant-key (snd native-permit)
    carried-is-supplied : carried ≡ W.M.val F.warrant δ
    carried-is-supplied = fromPathP {A = λ i → W.Receipt (grant-key i)} (λ i → snd (warrant i))

    after : W.Receipt (W.M.val-key F.key δ) → Total
    after t = native granted S.callback-typed (restore t)

    -- Execute the emitted reflected command while describing
    -- its warrant and every branch directly by the source derivations.
    -- The gated authorizer receives the source's entire moved receipt.
    module Dispatch (x : R.R.Key _) (adapter : C.Call.Policy x (C.compile g V d)) where
      private module Call = C.Call x (C.compile g V d) using (program)
      private module Emitted = Replay.Dispatch x (C.compile g V d) using (run)
      authorize : W.Receipt (W.M.val-key F.key δ) → W.Receipt (policy (W.M.val-key x δ) (W.M.val-key F.key δ))
      authorize u = Eval.M.Base.resume (Eval.M.val adapter δ) (δ , u)

      correct : Eval.M.execute (Call.program adapter) δ ≡ Eval.P.call
        (W.M.val-key F.key δ , authorize carried , λ t → fst (after t))
        (λ t → Eval.P.ret (snd (after t)))
      correct = Emitted.run adapter δ ∙ λ i → Eval.P.call
        (W.M.val-key F.key δ , authorize (carried-is-supplied (~ i)) , λ t → fst (callback t (~ i)))
        (λ t → Eval.P.ret (snd (callback t (~ i))))
