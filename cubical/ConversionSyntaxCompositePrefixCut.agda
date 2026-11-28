{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositePrefixCut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import ResidentProtocol as RP
import RelationalPlay
import HandlerFrontier as HF
import ConversionSyntaxCompositeBridge as Composite
import ConversionSyntaxCompositePrefix as Factor
import ConversionSyntaxCompositePrefixCutCases as Case

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e f}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e) (C : RelationalPlay.Between.Bridge T U f) where

  private
    module K = Composite.Chain S T U B C using
      (module BC; module CD; module L; module M; module R; WorldR; through; bridge)
    module LC = HF.Checkpoints S using (after; Trace)
    module MC = HF.Checkpoints T using (after; Trace)
    module RC = HF.Checkpoints U using (after; Trace)

  module Results {a d k b c} {A : K.L.World → Type a} {D : K.M.World → Type d} {E : K.R.World → Type k}
    (V01 : ∀ {x y} → K.BC.WorldR x y → A x → D y → Type b)
    (V12 : ∀ {y z} → K.CD.WorldR y z → D y → E z → Type c) where

    private
      open Composite.Chain.Results S T U B C {A = A} {D = D} {E = E} V01 V12 using
        (ValueR; fuse; view; ret-view; call-view)
      module R01 = RelationalPlay.Between.Lifted S T B {A = A} {D = D} V01 using (ProgramR; retR; callR)
      module R12 = RelationalPlay.Between.Lifted T U C {A = D} {D = E} V12 using (ProgramR)
      module R02 = RelationalPlay.Between.Lifted S U K.bridge {A = A} {D = E} ValueR using (ProgramR; program-level)
      module F = Factor.Chain.Results S T U B C {A = A} {D = D} {E = E} V01 V12 using
        (module P01; module P12; module P02; Parts; split; join; join-split; factor)
      open F using (module P01; module P12; module P02)

    -- With both outside residuals fixed, a frame still has two pieces of
    -- dependent evidence: the cut comparison and the comparison of programs
    -- over precisely that cut. Paths here carry the latter along the former.
    Frame : ∀ {x z} → K.L.Program A x → K.R.Program E z → Type R02.program-level
    Frame {x} {z} p r = Σ[ s ∈ K.WorldR x z ] R02.ProgramR s p r

    captured : ∀ {x z s p r} (n : ℕ) (g : R02.ProgramR {x} {z} s p r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → P02.PrefixR n g α γ →
      Frame (LC.after n p α .snd) (RC.after n r γ .snd)
    captured n g α γ h = P02.cutR n g α γ h , P02.residualR n g α γ h

    staged : ∀ {x y z s t p q r} (n : ℕ)
      (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) → F.Parts n g h α γ →
      Frame (LC.after n p α .snd) (RC.after n r γ .snd)
    staged {q = q} n g h α γ (β , left , right) =
      K.through (MC.after n q β .fst) (P01.cutR n g α β left) (P12.cutR n h β γ right) ,
      fuse (P01.residualR n g α β left) (P12.residualR n h β γ right)

    -- The middle continuation used by fuse is exactly the residual selected
    -- by the archived middle replies. A prefix ending at a call needs no
    -- extra reply to compare its suspended continuations.
    Goal : ∀ {x y z s t p q r} (n : ℕ)
      (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r) → Type _
    Goal {p = p} {r = r} n g h = (α : LC.Trace n p) (γ : RC.Trace n r) (parts : F.Parts n g h α γ) →
      captured n (fuse g h) α γ (F.join n g h α γ parts) ≡ staged n g h α γ parts

    join-frame : ∀ {x y z s t p q r} (n : ℕ)
      (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r) → Goal n g h
    join-frame zero g h = λ α γ parts → refl
    join-frame (suc n) = Case.Chain.Results.For.cases S T U B C {A = A} {D = D} {E = E} V01 V12 (Goal (suc n))
      (λ _ _ α γ parts → refl)
      (λ { _ _ g h (v , α) (w , γ) ((u , β) , (b , left) , (c , right)) →
         join-frame n (g v u b) (h u w c) α γ (β , left , right) })

    -- Conversely an already-captured composite frame recovers these same
    -- dependent components through the factorization of that particular archive.
    split-frame : ∀ {x y z s t p q r} (n : ℕ)
      (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) (archive : P02.PrefixR n (fuse g h) α γ) →
      captured n (fuse g h) α γ archive ≡ staged n g h α γ (F.split n g h α γ archive)
    split-frame n g h α γ archive =
      cong (captured n (fuse g h) α γ) (sym (F.join-split n g h α γ archive)) ∙
      join-frame n g h α γ (F.split n g h α γ archive)

    -- A second capture must start inside the middle program recovered at
    -- the first cut. Its archived comparisons factor over exactly that
    -- residual, even if the original three computations stay suspended.
    resume-factor : ∀ {x y z s t p q r} (n k : ℕ)
      (g : R01.ProgramR {x} {y} s p q) (h : R12.ProgramR {y} {z} t q r)
      (α : LC.Trace n p) (γ : RC.Trace n r) (archive : P02.PrefixR n (fuse g h) α γ)
      (α′ : LC.Trace k (LC.after n p α .snd)) (γ′ : RC.Trace k (RC.after n r γ .snd)) →
      let β , left , right = F.split n g h α γ archive
      in P02.PrefixR k (P02.residualR n (fuse g h) α γ archive) α′ γ′ ≃
         F.Parts k (P01.residualR n g α β left) (P12.residualR n h β γ right) α′ γ′
    resume-factor n k g h α γ archive α′ γ′ =
      let β , left , right = F.split n g h α γ archive
      in pathToEquiv (cong (λ fr → P02.PrefixR k (snd fr) α′ γ′) (split-frame n g h α γ archive)) ∙ₑ
         F.factor k (P01.residualR n g α β left) (P12.residualR n h β γ right) α′ γ′
