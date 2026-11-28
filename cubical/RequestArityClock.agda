{-# OPTIONS --cubical --safe --guardedness #-}
module RequestArityClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isEmbedding-inr)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; ΣPath≃PathΣ)
import PureLambdaNormal as L
import PureLambdaFullCoherence
import ResidentLanguage
import RequestConversion

module Model {ℓ} (K T : Type ℓ) (F : K → Type ℓ) (gate : K → K → K) where
  module H = PureLambdaFullCoherence.Model K T
  module D = H.C.D
  module M = ResidentLanguage.Machine K F gate
  module P = M.P
  module C = RequestConversion.At K F gate

  module At (x : K) (A : K → Type ℓ) where
    Payload = C.Payload x A
    Frame = Σ K Payload

    enact : Frame → P.Program A x
    enact (q , w) = C.enact {q = q} w

    -- Reading the first protocol instruction recovers the key and the full
    -- suspended request, down to its dependent destination and continuation.
    split : P.Program A x → A x ⊎ Frame
    split (P.ret y) = inl y
    split (P.call (q , w , dest) k) = inr (q , w , dest , k)

    put : A x ⊎ Frame → P.Program A x
    put (inl y) = P.ret y
    put (inr d) = enact d

    private
      head-equiv : (A x ⊎ Frame) ≃ P.Program A x
      head-equiv = isoToEquiv (iso put split
        (λ { (P.ret y) → refl ; (P.call o k) → refl })
        (λ { (inl y) → refl ; (inr w) → refl }))

    enact-paths : (v w : Frame) → (v ≡ w) ≃ (enact v ≡ enact w)
    enact-paths v w = (cong inr , isEmbedding-inr v w) ∙ₑ congEquiv head-equiv

    module Conversion {Γ} {t u : L.Term Γ L.key} (γ : D.Env Γ)
       (e : t L.≈ u) {z : K} (start : Payload (D.eval t γ)) (finish : Payload z) where
      -- The authored part consumes t → u. Its successor is any actual
      -- clock u → z whose lifted packet agrees with the saved endpoint.
      Residual : Type ℓ
      Residual = Σ[ r ∈ D.eval u γ ≡ z ]
        PathP (λ i → Payload ((D.sound e γ ∙ r) i)) start finish

      exact : Residual ≃ (enact (_ , start) ≡ enact (z , finish))
      exact = Σ-cong-equiv-fst {B = λ p → PathP (λ i → Payload (p i)) start finish}
                (compPathlEquiv (D.sound e γ))
            ∙ₑ ΣPath≃PathΣ ∙ₑ enact-paths _ _

      clock : (v : Residual) →
        cong (C.request-key x) (fst exact v) ≡ D.sound e γ ∙ fst v
      clock v = refl

      -- Transport an entire run. Both the terminating cut and the
      -- result in its local fiber follow the archived request path.
      replay : (d : Residual) → P.Play (enact (_ , start)) → P.Play (enact (z , finish))
      replay d = subst P.Play (fst exact d)

      result-line : (d : Residual) (ρ : P.Play (enact (_ , start))) →
        Path (Σ K A)
          (P.end (enact (_ , start)) ρ , P.value (enact (_ , start)) ρ)
          (P.end (enact (z , finish)) (replay d ρ) , P.value (enact (z , finish)) (replay d ρ))
      result-line d ρ i = P.end (fst exact d i) (run i) , P.value (fst exact d i) (run i)
        where run = subst-filler P.Play (fst exact d) ρ

    module Compare {Γ} {t u : L.Term Γ L.key} (γ : D.Env Γ)
      (e f : t L.≈ u) {z : K} (start : Payload (D.eval t γ)) (finish : Payload z) where
      module E = Conversion γ e start finish
      module F′ = Conversion γ f start finish

      -- A change of authored derivation cannot cancel a distinct external
      -- path. This recovers the residual from equal *program paths*,
      -- even when both request programs have the same endpoint.
      clocks : (v : E.Residual) (w : F′.Residual) →
        fst E.exact v ≡ fst F′.exact w → fst v ≡ fst w
      clocks v w p = fst (invEquiv (congEquiv (compPathlEquiv (D.sound e γ))))
        (cong (cong (C.request-key x)) p ∙ cong (_∙ fst w) (H.all-derivations f e γ))

      -- Presentation independence retains the entire space of possible
      -- relations between runs, including witnesses between two lifts.
      change : E.Residual ≃ F′.Residual
      change = E.exact ∙ₑ invEquiv F′.exact
