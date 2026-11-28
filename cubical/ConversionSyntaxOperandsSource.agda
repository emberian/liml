{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxOperandsSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.List.Base using (List; []; _∷_)
import ConversionSyntaxOperandsExecution
import ConversionSyntaxCompiler

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module Compiler = ConversionSyntaxCompiler.Over Atom Edge m
  module F = Compiler.F
  module R = F.R

  module At (G : R.Gnd) where
    module VM = ConversionSyntaxOperandsExecution.Over.At Atom Edge m G
    module Spec = R.Src.Run G
    module M = R.O.Sem G
    module P = VM.P

    -- A journal event keeps its actual starting world, operation (including
    -- an authored crossing path or channel, warrant and route), and its reply.
    Event : Type m
    Event = Σ[ x ∈ P.World ] Σ[ o ∈ P.Command x ] P.Answer x o
    journal : ∀ {v x} {A : P.World → Type v} (p : P.Program A x) → P.Play p → List Event
    journal (P.ret _) _ = []
    journal {x = x} (P.call o k) (v , ρ) = (x , o , v) ∷ journal (k v) ρ

    module ClosedOver {Γ x a} (s : R.Src.Code Γ x a) (γ : M.Env Γ) where
      Result : P.World → Type m
      Result w = M.El a (γ , w)
      executed source : P.Program Result (M.val-key x γ)
      executed = VM.run (F.compile s) γ
      source = Spec.run s γ

      abstract
        exact : executed ≡ source
        exact = VM.adequate (F.compile s) γ ∙ Compiler.At.compile-exact G s γ

      receipts : P.Play executed ≃ P.Play source
      receipts = pathToEquiv (cong P.Play exact)

      module Receipt (ρ : P.Play executed) where
        replay : P.Play source
        replay = fst receipts ρ
        private
          path : PathP (λ i → P.Play (exact i)) ρ replay
          path = subst-filler P.Play exact ρ
        same-journal : journal executed ρ ≡ journal source replay
        same-journal i = journal (exact i) (path i)
        same-cut : P.end executed ρ ≡ P.end source replay
        same-cut i = P.end (exact i) (path i)
        same-value : PathP (λ i → Result (same-cut i)) (P.value executed ρ) (P.value source replay)
        same-value i = P.value (exact i) (path i)

      module Observation {v} (Q : List Event → Σ P.World Result → Type v) where
        sees : ∀ {w} (p : P.Program Result w) → P.Play p → Type v
        sees p ρ = Q (journal p ρ) (P.end p ρ , P.value p ρ)
        box : P.Box executed (sees executed) ≃ P.Box source (sees source)
        box = pathToEquiv (λ i → P.Box (exact i) (sees (exact i)))
        diamond : P.Diamond executed (sees executed) ≃ P.Diamond source (sees source)
        diamond = pathToEquiv (λ i → P.Diamond (exact i) (sees (exact i)))
