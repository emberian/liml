{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayScanResume where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.Data.Sum.Base using (inl; inr)
import ConversionSyntaxCapture
import ConversionSyntaxReplayScan as Scan
import ConversionSyntaxReflected as Ref

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module S = Ref.Source Atom Edge
  module Growth {m} (Old : S.O.Ground m) (Fresh : S.O.Ground.World Old → Type m) where
    private module V = Scan.Source.Growth Atom Edge Old Fresh
    open V using (Report; clear; found; scan; module Right; module RC)
    private
      module P = Right.L.P
      module Cap = ConversionSyntaxCapture.Over.At Atom Edge m V.New
      World = S.O.Ground.World Old

    first : Report → Report → Report
    first clear later = later
    first r@(found _ _) later = r

    private
      advance : ℕ → ℕ → ℕ
      advance zero j = j
      advance (suc n) j = advance n (suc j)

      advance-plus : (n j : ℕ) → advance n j ≡ n + j
      advance-plus zero j = refl
      advance-plus (suc n) j = advance-plus n (suc j) ∙ +-suc n j

      chunk : ∀ {a y} {A : World → Type a} (j n k : ℕ) (p : P.Program A y)
        (u : RC.Trace (n + k) p) →
        let α , β = RC.refine n k p .fst u
        in scan j (n + k) p u ≡ first (scan j n p α)
          (scan (advance n j) k (RC.after n p α .snd) β)
      chunk j zero k p u = refl
      chunk j (suc n) zero (P.ret _) u = refl
      chunk j (suc n) (suc k) (P.ret _) u = refl
      chunk j (suc n) zero (P.call (Right.travel _ _) h) (x , u) = chunk (suc j) n zero (h x) u
      chunk j (suc n) (suc k) (P.call (Right.travel _ _) h) (x , u) = chunk (suc j) n (suc k) (h x) u
      chunk j (suc n) zero (P.call (Right.query _ _) h) (inl x , u) = chunk (suc j) n zero (h (inl x)) u
      chunk j (suc n) (suc k) (P.call (Right.query _ _) h) (inl x , u) = chunk (suc j) n (suc k) (h (inl x)) u
      chunk j (suc n) zero (P.call (Right.query _ _) h) (inr x , u) = refl
      chunk j (suc n) (suc k) (P.call (Right.query _ _) h) (inr x , u) = refl

    incremental : ∀ {a y} {A : World → Type a} (j n k : ℕ) (p : P.Program A y)
      (u : RC.Trace (n + k) p) →
      let α , β = RC.refine n k p .fst u
      in scan j (n + k) p u ≡ first (scan j n p α)
        (scan (n + j) k (RC.after n p α .snd) β)
    incremental j n k p u = chunk j n k p u ∙
      cong (λ i → first (scan j n p α) (scan i k (RC.after n p α .snd) β)) (advance-plus n j)
      where
      α = RC.refine n k p .fst u .fst
      β = RC.refine n k p .fst u .snd

    module Compiled {Γ x a} (c : S.Code Γ x a) (γ : Right.M.Env Γ)
                    (j n k : ℕ) (u : RC.Trace (n + k) (Right.run c γ)) where
      private
        p = Right.run c γ
        α = RC.refine n k p .fst u .fst
        β = RC.refine n k p .fst u .snd
      module Archive = Cap.Source c γ n α

      -- The second receipt addresses the restored instructions at their
      -- recorded world. Carry the receipt itself along the compiler's path.
      restored-trace : RC.Trace k (Cap.restore Archive.saved)
      restored-trace = subst (RC.Trace k) (sym Archive.original-residual) β

      resume-scan : scan j (n + k) p u ≡ first (scan j n p α)
        (scan (n + j) k (Cap.restore Archive.saved) restored-trace)
      resume-scan = incremental j n k p u ∙ cong (first (scan j n p α))
        (λ i → scan (n + j) k (Archive.original-residual (~ i))
                  (subst-filler (RC.Trace k) (sym Archive.original-residual) β i))
