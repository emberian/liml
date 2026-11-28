{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffResident where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*; tt)
import GenerativeHandoffScript as S
import GenerativeRequestMeaning
import ResidentLanguage

-- Both the live protocol and the stored conversion use this same closure.
module Model {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  Ticket = Unit* {ℓ}
  stable : (k : K) → (Σ Ticket (λ _ → F k)) ≃ F k
  stable k = isoToEquiv (iso snd (λ w → tt* , w) (λ _ → refl) (λ { (lift tt , _) → refl }))
  private module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (ret)

  module At (x : K) (w : F x) where
    private module R = GenerativeRequestMeaning.Model.At K Ticket (λ k _ → F k) F stable S.Scope x F (λ _ → P.ret) using (Origin; seal)
    origin : R.Origin
    origin = R.seal S.valid S.script ((tt* , x , tt*) , tt* , w)
    module Code = GenerativeRequestMeaning.Model.At.SourceAt K Ticket (λ k _ → F k) F stable S.Scope x F
      (λ _ → P.ret) origin using (key-path; key-derivation; ρ; γ; loc; destination-derivation; result; result-authored)
