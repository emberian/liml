{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayReportLocal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEq; isContr→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (Unit*; tt*; isContrUnit*)
import ConversionSyntaxReflected
import ConversionSyntaxRelation
import ReflectedParametricGrowth
import ConversionSyntaxReplayScan
import ConversionSyntaxReplayEligibility

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Src = ConversionSyntaxReflected.Source Atom Edge
  module Growth {m} (Old : Src.O.Ground m) (Fresh : Src.O.Ground.World Old → Type m) where
    private
      module Base = ReflectedParametricGrowth.Install.Growth Atom Edge Old Fresh
      module Left = Src.Run Old
      module Right = Src.Run Base.R
      module Rel = ConversionSyntaxRelation.Over.For Atom Edge Old Base.R Base.rel
    open Base.G using (World)
    module Read = ConversionSyntaxReplayScan.Source.Growth Atom Edge Old Fresh
    open Read public using (Event; event; Report; clear; found; Clear; scan)

    Eligible : ∀ {y} (o : Right.Op y) → Right.Response y o → Type m
    Eligible (Right.travel _ _) _ = Unit*
    Eligible (Right.query _ _) (inl _) = Unit*
    Eligible (Right.query _ _) (inr _) = ⊥*

    local : ∀ {x y s c d} (h : Rel.Related {x} {y} s c d) (u : Right.Response y d) →
            (Σ[ v ∈ Left.Response x c ] Rel.replyR h v u) ≃ Eligible d u
    local (Rel.at-path _ _) _ = isContr→Equiv ((tt* , tt*) , λ _ → refl) isContrUnit*
    local (Rel.at-port _ h) (inl b) = isContr→Equiv (Base.unique-old-source (h .fst) b) isContrUnit*
    local (Rel.at-port _ h) (inr f) = isoToEquiv (iso
      (λ vt → lift (Base.fresh-has-no-predecessor (h .fst) (vt .fst) f (vt .snd)))
      (λ z → Empty.rec (lower z)) (λ z → Empty.rec (lower z))
      (λ vt → Empty.rec (Base.fresh-has-no-predecessor (h .fst) (vt .fst) f (vt .snd))))

    module Inputs = ConversionSyntaxReplayEligibility.Ground.Check Right.signature Eligible

    private
      skip : ∀ {j} {A : Type j} → (Σ[ _ ∈ Unit* {m} ] A) ≃ A
      skip = isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl))

    accurate : ∀ {b y} {B : World → Type b} (offset n : ℕ) (q : Right.L.P.Program B y)
                 (β : Read.RC.Trace n q) → Inputs.All n q β ≃ Clear (scan offset n q β)
    accurate j zero q β = idEquiv _
    accurate j (suc n) (Right.L.P.ret _) β = idEquiv _
    accurate j (suc n) (Right.L.P.call (Right.travel _ _) k) (u , β) =
      skip ∙ₑ accurate (suc j) n (k u) β
    accurate j (suc n) (Right.L.P.call (Right.query _ _) k) (inl b , β) =
      skip ∙ₑ accurate (suc j) n (k (inl b)) β
    accurate j (suc n) (Right.L.P.call (Right.query _ _) k) (inr f , β) =
      isoToEquiv (iso fst (λ z → Empty.rec (lower z)) (λ z → Empty.rec (lower z))
                      (λ pair → Empty.rec (lower (pair .fst))))

