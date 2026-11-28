{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontierCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isPropΣ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; isProp≤; suc-≤-suc; pred-≤-pred; zero-≤; ¬-<-zero)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReplayPrefix as PR
import FirstUnmatchedReply
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

-- Returning the remaining program at the budget makes a prefix a *complete*
-- receipt of a different program. No choice of replies after the cut enters.
module Capture {w c r} (S : RP.Signature w c r) {a} (A : RP.Signature.World S → Type a) where
  module P = RP.Protocol S
  module C = HF.Checkpoints S

  capture : ∀ {x} → ℕ → P.Program A x → P.Program (P.Program A) x
  capture zero p = P.ret p
  capture (suc n) (P.ret v) = P.ret (P.ret v)
  capture (suc n) (P.call o k) = P.call o (λ v → capture n (k v))

  receipt : ∀ {x} (n : ℕ) (p : P.Program A x) → C.Trace n p → P.Play (capture n p)
  receipt zero _ _ = tt*
  receipt (suc n) (P.ret _) _ = tt*
  receipt (suc n) (P.call _ k) (v , t) = v , receipt n (k v) t

  private
    prefix : ∀ {x} (n : ℕ) (p : P.Program A x) → P.Play (capture n p) → C.Trace n p
    prefix zero _ _ = tt*
    prefix (suc n) (P.ret _) _ = tt*
    prefix (suc n) (P.call _ k) (v , t) = v , prefix n (k v) t

    recover-play : ∀ {x} (n : ℕ) (p : P.Program A x) (t : P.Play (capture n p)) →
                   receipt n p (prefix n p t) ≡ t
    recover-play zero _ _ = refl
    recover-play (suc n) (P.ret _) _ = refl
    recover-play (suc n) (P.call _ k) (v , t) i = v , recover-play n (k v) t i

    recover-prefix : ∀ {x} (n : ℕ) (p : P.Program A x) (t : C.Trace n p) →
                     prefix n p (receipt n p t) ≡ t
    recover-prefix zero _ _ = refl
    recover-prefix (suc n) (P.ret _) _ = refl
    recover-prefix (suc n) (P.call _ k) (v , t) i = v , recover-prefix n (k v) t i

  recorded : ∀ {x} (n : ℕ) (p : P.Program A x) → C.Trace n p ≃ P.Play (capture n p)
  recorded n p = isoToEquiv (iso (receipt n p) (prefix n p) (recover-play n p) (recover-prefix n p))

  -- The returned object is the residual at the actual reached cut.
  at-cut : ∀ {x} (n : ℕ) (p : P.Program A x) (t : C.Trace n p) →
           C.readAt (capture n p) (receipt n p t) ≡ C.after n p t
  at-cut zero _ _ = refl
  at-cut (suc n) (P.ret _) _ = refl
  at-cut (suc n) (P.call _ k) (v , t) = at-cut n (k v) t

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R
  module LC = HF.Checkpoints S
  module RC = HF.Checkpoints T

  module Lifted {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Lifted B ValueR
    module Prefix = PR.Between.Lifted S T B ValueR
    module Left = Capture S A
    module Right = Capture T D
    module Relation = P.Lifted B ProgramR
    module Sources = FirstUnmatchedReply.Analysis S T B ValueR
    private module Capped = FirstUnmatchedReply.Analysis S T B ProgramR

    captureR : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) →
               Relation.ProgramR s (Left.capture n p) (Right.capture n q)
    captureR zero d = Relation.retR d
    captureR (suc n) d@(retR _) = Relation.retR d
    captureR (suc n) (callR o k) = Relation.callR o (λ v u h → captureR n (k v u h))

    private
      compare : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (α : LC.Trace n p) (β : RC.Trace n q) →
                Prefix.PrefixR n d α β ≡ Relation.PlayR (captureR n d) (Left.receipt n p α) (Right.receipt n q β)
      compare zero d _ _ = refl
      compare (suc n) (retR _) _ _ = refl
      compare (suc n) (callR o k) (v , α) (u , β) i = Σ[ h ∈ P.Bridge.AnswerR B o v u ] compare n (k v u h) α β i

    Origins : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) → RC.Trace n q → Type (ℓ-max r₀ e)
    Origins {p = p} n d β = Σ[ α ∈ LC.Trace n p ] Prefix.PrefixR n d α β

    origins-as-receipts : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) →
      Origins n d β ≃ Capped.LeftLifts (captureR n d) (Right.receipt n q β)
    origins-as-receipts {p = p} n d β = Σ-cong-equiv (Left.recorded n p) (λ α → pathToEquiv (compare n d α β))

    First : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) → RC.Trace n q → Type (ℓ-max r₀ e)
    First zero d β = Lift {j = ℓ-max r₀ e} ⊥
    First (suc n) (retR _) β = Lift {j = ℓ-max r₀ e} ⊥
    First (suc n) (callR o k) (u , β) = (Sources.AnswerSources o u → ⊥) ⊎
      (Σ[ c ∈ isContr (Sources.AnswerSources o u) ] First n (k (c .fst .fst) u (c .fst .snd)) β)

    private
      as-captured : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) →
                    First n d β ≡ Capped.FirstUnmatched (captureR n d) (Right.receipt n q β)
      as-captured zero d _ = refl
      as-captured (suc n) (retR _) _ = refl
      as-captured (suc n) (callR o k) (u , β) i = (Sources.AnswerSources o u → ⊥) ⊎
        (Σ[ c ∈ isContr (Sources.AnswerSources o u) ] as-captured n (k (c .fst .fst) u (c .fst .snd)) β i)

    classify : Sources.DecideSources → ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) →
               isContr (Origins n d β) ⊎ First n d β
    classify choose {q = q} n d β with Capped.classify choose (captureR n d) (Right.receipt n q β)
    ... | inl c = inl (isOfHLevelRespectEquiv 0 (invEquiv (origins-as-receipts n d β)) c)
    ... | inr first = inr (transport (sym (as-captured n d β)) first)

    no-source : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) →
                First n d β → Origins n d β → ⊥
    no-source {q = q} n d β first origin = Capped.no-source (captureR n d) (Right.receipt n q β) (transport (as-captured n d β) first)
      (origins-as-receipts n d β .fst origin)

    first-is-prop : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q) → isProp (First n d β)
    first-is-prop {q = q} n d β = isOfHLevelRespectEquiv 1 (pathToEquiv (sym (as-captured n d β)))
      (Capped.first-is-prop (captureR n d) (Right.receipt n q β))

