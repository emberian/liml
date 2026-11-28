{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationFusion where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeEnvironmentComposition
import GenerativeObservationSource as S
import GenerativeObservationDispatch as Dispatch
import GenerativeObservationTransport as Transport

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = Dispatch.Model Addr K T Answers using (module W; module D; Paid; Installation; module Installed)
  module I = M.W.I using (on)
  module E = GenerativeEnvironmentComposition.Model K T Answers using (execute; write; write-paid; execute-id; module Chain)

  module Installed (table : M.Installation) where
    private module R = M.Installed table using (start; frame-path; Scope; module P)
    private module Move = Transport.Model.Installation Addr K T Answers table using (module For)

    evaluate-map : ∀ {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ)
      (p : S.Frame Addr s) (e : R.Scope t) (cut : K) → let v = I.on (E.execute {s = s} {t} σ fit) e in
      R.start (S.reindex σ fit p) (fst e) (snd e) cut ≡ R.start p (fst v) (snd v) cut
    evaluate-map {s = s} {t} σ fit p (δ , ν) cut = Move.For.regraft {s = s} {t} σ fit δ ν
      (M.D.subEnv σ δ) (E.write {s = s} {t} σ fit δ ν) (λ _ → refl) (E.write-paid {s = s} {t} σ fit δ ν) p cut

    identity : ∀ {Γ} {s : G.Tel Γ} (p : S.Frame Addr s) (e : R.Scope s) (cut : K) →
      R.start (S.reindex L.idS (Z.identity {T = s}) p) (fst e) (snd e) cut ≡ R.start p (fst e) (snd e) cut
    identity {s = s} p e cut = evaluate-map {s = s} {s} L.idS (Z.identity {T = s}) p e cut
      ∙ R.frame-path p (λ i → I.on (E.execute-id s i) e) refl

    -- Any program equality above or below moves the actual selected play
    -- and preserves the dependent package returned by that interaction.
    module Receipt {cut : K} {f g : R.P.Program (λ _ → M.Paid) cut} (edge : f ≡ g) where
      carry : R.P.Play f → R.P.Play g
      carry = R.P.moved-play refl edge

      same-result : (r : R.P.Play f) → R.P.value f r ≡ R.P.value g (carry r)
      same-result = R.P.value-path refl edge

    module Chain {Γ Δ Ξ} {s : G.Tel Γ} {u : G.Tel Δ} {z : G.Tel Ξ}
      (σ : L.Sub Γ Δ) (τ : L.Sub Δ Ξ) (f : Z.SubFit s u σ) (g : Z.SubFit u z τ) where
      private module C = E.Chain {s = s} {u} {z} σ τ f g using (στ; fusion)

      -- Fusing the two *written* environments rebuilds the same live
      -- program as substituting into the body and the callback twice.
      -- The callback can issue more guarded reads following either method result.
      fusion : (p : S.Frame Addr s) (e : R.Scope z) (cut : K) →
        R.start (S.reindex C.στ (Z.compose {T = s} {u} {z} f g) p) (fst e) (snd e) cut ≡
        R.start (S.reindex τ g (S.reindex σ f p)) (fst e) (snd e) cut
      fusion p e cut = evaluate-map {s = s} {z} C.στ (Z.compose {T = s} {u} {z} f g) p e cut
        ∙ R.frame-path p (λ i → I.on (C.fusion i) e) refl
        ∙ sym (evaluate-map {s = u} {z} τ g (S.reindex σ f p) e cut
          ∙ evaluate-map {s = s} {u} σ f p (I.on (E.execute {s = u} {z} τ g) e) cut)
