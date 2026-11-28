{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeCaptureEvidence where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSource as S
import GenerativeNativeSpecialization as Spec
import GenerativeNativePlan as Plan
import GenerativeNativeCut as Cut
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import ConversionFrameFlight as Clock
import GenerativeReplayPayments
import GenerativeLiftWarrants
import GenerativeWarrantStructural
import GenerativeObservationSource as Obs
import GenerativeObservationTransport

module Model (E : Clock.Fact → Type) (home : Bool) where
  private module Current = Cut.Cut E home using (src; Paid; paid-cut; module W)
  Answers : ℕ → ℕ → Type
  Answers k t = E (Current.src , k , t)

  private module A = GenerativeObservationTransport.Model ℕ ℕ ℕ Answers using (module At)
  private module W = Current.W
  private module D = W.D
  private module B = W.B
  private module Replay = GenerativeReplayPayments.Model ℕ ℕ Answers using (module Replay)
  private module Binder = GenerativeLiftWarrants.Model ℕ ℕ Answers using (sub-paid; under-sub-paid)
  private module Law = GenerativeWarrantStructural.Model ℕ ℕ Answers using (weakenW)

  -- Keep the body of a proof. Even when its numeric coordinates coincide,
  -- no equality of distinct elements of E is assumed.
  Receipt = Σ[ k ∈ ℕ ] Σ[ t ∈ ℕ ] Answers k t

  private
    at-words : {k t k′ t′ : ℕ} → k ≡ k′ → t ≡ t′ → Answers k t → Receipt
    at-words {k′ = k′} {t′} p q h = k′ , t′ , transport (λ i → Answers (p i) (q i)) h

    locate : {k t k′ t′ : ℕ} (p : k ≡ k′) (q : t ≡ t′) (h : Answers k t) →
      (k , t , h) ≡ at-words p q h
    locate p q h i = p i , q i , transport-filler (λ j → Answers (p j) (q j)) h i

  module At {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (g : Q.Ground Δ) (valid : G.Valid U)
    (σ : L.Sub Γ Δ) (fit : Z.SubFit T U σ) (req : S.Request T) (δ : D.Env Δ) where

    private module Capt = Spec.Capture g valid σ fit req δ
    private module Run = Capt.Run
    private module Src = S.Request req
    private module Loaded = S.Request Capt.closed

    module Open (paid : Current.Paid Run.env) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where
      η : W.WEnv U δ
      η = invEq (Current.paid-cut g U δ) paid

      private module P = Replay.Replay {s = T} {u = U} σ fit δ η γ q using (canonical)
      ξ : W.WEnv T γ
      ξ = fst (fst P.canonical)

      private
        slots = snd (fst P.canonical)
        header = Obs.pay Src.key Src.permit Src.key-typed Src.permit-typed
        footer = Obs.pay Src.destination Src.callback Src.destination-typed Src.callback-typed
        head-line : (D.eval Loaded.key δ , D.eval Loaded.permit δ , W.evalW Loaded.permit-typed δ η) ≡
          (D.eval Src.key γ , D.eval Src.permit γ , W.evalW Src.permit-typed γ ξ)
        head-line = A.At.operand {s = T} {t = U} σ fit δ η γ ξ q slots header

      native-permit : Receipt
      native-permit = at-words (sym Run.key-correct) (sym Run.warrant-correct) (W.evalW Loaded.permit-typed δ η)

      permit-agrees : native-permit ≡ (D.eval Src.key γ , D.eval Src.permit γ , W.evalW Src.permit-typed γ ξ)
      permit-agrees = sym (locate (sym Run.key-correct) (sym Run.warrant-correct) _) ∙ head-line

      -- An independently delivered proof is first moved from its physical
      -- slot into the loaded key family. Its path then pays the new binder
      -- in the old source environment; the old slots come from the capture.
      module Delivery (x : ℕ) (input : Answers (Plan.Plan.key Run.resident) x) where
        private
          old = G.reply Src.key
          new = G.reply Loaded.key
          h₀ = transport (λ i → Answers (Run.key-correct i) x) input
          h₁ = transport (λ i → Answers (fst (head-line i)) x) h₀
          under = B.under-sub {a = L.ticket} σ δ γ q x
          δ⁺ = D.extend {A = L.ticket} δ x
          γ⁺ = D.extend {A = L.ticket} γ x
          η⁺ = W.extendW {s = U} {A = new} η h₀
          ξ⁺ = W.extendW {s = T} {A = old} ξ h₁
          fit⁺ = Z.liftSub {T = T} {U = U} {A = old} fit
          enters = Binder.under-sub-paid {s = T} {u = U} Law.weakenW σ fit {δ} η {γ} ξ q slots {A = old} x
            {h₀ = h₀} {h₁} (transport-filler (λ i → Answers (fst (head-line i)) x) h₀)
          dp = fst (Run.continuation-correct x)
          cp = snd (Run.continuation-correct x)
          computed = W.evalW Loaded.callback-typed δ⁺ η⁺

        native-result : Receipt
        native-result = at-words (sym dp) (sym cp) computed

        source-result : Receipt
        source-result = D.eval Src.destination γ⁺ , D.eval Src.callback γ⁺ , W.evalW Src.callback-typed γ⁺ ξ⁺

        callback-agrees : native-result ≡ source-result
        callback-agrees = sym (locate (sym dp) (sym cp) computed) ∙
          A.At.operand {s = G.snoc T old} {t = G.snoc U new} (L.liftS σ) fit⁺ δ⁺ η⁺ γ⁺ ξ⁺ under enters footer
