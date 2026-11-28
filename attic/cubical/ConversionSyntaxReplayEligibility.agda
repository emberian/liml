{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayEligibility where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import HandlerFrontier
import RelationalPlay
import ConversionSyntaxReplayPrefix as Archived

module Ground {m} (T : RP.Signature m m m) where
  module R = RP.Protocol T
  module RC = HandlerFrontier.Checkpoints T

  module Check (Eligible : ∀ {y} (o : R.Command y) → R.Answer y o → Type m) where
    All : ∀ {b y} {B : R.World → Type b} (n : ℕ) (q : R.Program B y) → RC.Trace n q → Type m
    All zero q _ = Unit*
    All (suc n) (R.ret _) _ = Unit*
    All (suc n) (R.call o k) (v , β) = Eligible o v × All n (k v) β

module Between {m} (S T : RP.Signature m m m) where
  module P = RelationalPlay.Between S T
  module Cuts = Archived.Between S T
  module L = P.L
  module R = P.R

  -- The target can audit its own inputs whenever eligibility of a single
  -- reply classifies all of its possible source witnesses. This lifts to
  -- a dependent prefix, even when a witness changes the next comparison.
  module Audit {a b z} (B : P.Bridge m) {A : L.World → Type a} {D : R.World → Type b}
               (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z)
               (Eligible : ∀ {y} (o : R.Command y) → R.Answer y o → Type m) where
    module F = Cuts.Lifted B ValueR
    open P.Bridge B
    open P.Lifted B ValueR
    open Ground.Check T Eligible

    Origins : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) → Cuts.RC.Trace n q → Type m
    Origins {p = p} n d β = Σ[ α ∈ Cuts.LC.Trace n p ] F.PrefixR n d α β

    module _ (local : ∀ {x y s c d} (o : CommandR {x} {y} s c d) (u : R.Answer y d) →
                      (Σ[ v ∈ L.Answer x c ] AnswerR o v u) ≃ Eligible d u) where
      exact : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : Cuts.RC.Trace n q) →
              Origins n d β ≃ All n q β
      exact zero d β = isoToEquiv (iso (λ _ → tt*) (λ _ → tt* , tt*) (λ _ → refl) (λ _ → refl))
      exact (suc n) (retR _) _ = isoToEquiv (iso (λ _ → tt*) (λ _ → tt* , tt*) (λ _ → refl) (λ _ → refl))
      exact (suc n) (callR o k) (u , β) = isoToEquiv
        (iso (λ { ((v , α) , t , h) → (v , t) , α , h })
             (λ { ((v , t) , α , h) → (v , α) , t , h }) (λ _ → refl) (λ _ → refl))
        ∙ₑ Σ-cong-equiv (local o u) (λ vt → exact n (k (vt .fst) u (vt .snd)) β)
