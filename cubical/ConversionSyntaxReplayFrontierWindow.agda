{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontierWindow where

open import Cubical.Foundations.Prelude using (Type; ℓ-max; isContr; Σ-syntax; _,_; fst; snd; lower; _≡_; refl; cong; subst; sym)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΣ)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; isProp≤; suc-≤-suc; pred-≤-pred; zero-≤; ¬-<-zero)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReplayFrontier as Front
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  private
    module P = RelationalPlay.Between S T using (Bridge; module Bridge; module Lifted)
    module R = RP.Protocol T using (Program; ret; call)
    module RC = HF.Checkpoints T using (Trace; refine)

  module Lifted {e a b z} (B : P.Bridge e) {A : RP.Signature.World S → Type a} {D : RP.Signature.World T → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Lifted B {A = A} {D = D} ValueR using (ProgramR; retR; callR)
    open Front.Between.Lifted S T B {A = A} {D = D} ValueR using (First; offset; first-is-prop; module Sources)

    take : ∀ {y} (n m : ℕ) (q : R.Program D y) → RC.Trace (n + m) q → RC.Trace n q
    take zero m q β = tt*
    take (suc n) m (R.ret _) β = tt*
    take (suc n) m (R.call _ h) (u , β) = u , take n m (h u) β

    take-refine : ∀ {y} (n m : ℕ) (q : R.Program D y) (β : RC.Trace (n + m) q) →
                  take n m q β ≡ fst (RC.refine n m q .fst β)
    take-refine zero m q β = refl
    take-refine (suc n) zero (R.ret _) β = refl
    take-refine (suc n) (suc m) (R.ret _) β = refl
    take-refine (suc n) zero (R.call _ h) (u , β) i = u , take-refine n zero (h u) β i
    take-refine (suc n) (suc m) (R.call _ h) (u , β) i = u , take-refine n (suc m) (h u) β i

    private
      -- The extension, its offset equation, and the restriction all follow
      -- the successor selected by the same source witness.
      record Evidence {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) : Type (ℓ-max r₁ (ℓ-max r₀ e)) where
        field
          bound : (β : RC.Trace n q) (f : First n d β) → offset n d β f < n
          extend : (β : RC.Trace (n + m) q) → First n d (take n m q β) → First (n + m) d β
          stable : (β : RC.Trace (n + m) q) (f : First n d (take n m q β)) →
                   offset (n + m) d β (extend β f) ≡ offset n d (take n m q β) f
          shorten : (β : RC.Trace (n + m) q) (f : First (n + m) d β) →
                    offset (n + m) d β f < n → First n d (take n m q β)

      evidence : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) → Evidence n m d
      evidence zero m d = record
        { bound = λ _ f → Empty.rec (lower f)
        ; extend = λ _ f → Empty.rec (lower f)
        ; stable = λ _ f → Empty.rec (lower f)
        ; shorten = λ _ _ lt → Empty.rec (¬-<-zero lt)
        }
      evidence (suc n) m (retR _) = record
        { bound = λ _ f → Empty.rec (lower f)
        ; extend = λ _ f → Empty.rec (lower f)
        ; stable = λ _ f → Empty.rec (lower f)
        ; shorten = λ _ f _ → Empty.rec (lower f)
        }
      evidence (suc n) m (callR o k) = record
        { bound = λ where
            (u , β) (inl _) → suc-≤-suc zero-≤
            (u , β) (inr (c , f)) → suc-≤-suc (Evidence.bound (tail u c) β f)
        ; extend = λ where
            (u , β) (inl missing) → inl missing
            (u , β) (inr (c , f)) → inr (c , Evidence.extend (tail u c) β f)
        ; stable = λ where
            (u , β) (inl _) → refl
            (u , β) (inr (c , f)) → cong suc (Evidence.stable (tail u c) β f)
        ; shorten = λ where
            (u , β) (inl missing) _ → inl missing
            (u , β) (inr (c , f)) lt →
              inr (c , Evidence.shorten (tail u c) β f (pred-≤-pred lt))
        }
        where
        tail : ∀ u (c : isContr (Sources.AnswerSources o u)) → Evidence n m (k (c .fst .fst) u (c .fst .snd))
        tail u c = evidence n m (k (c .fst .fst) u (c .fst .snd))

    before-cut : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace n q)
                 (f : First n d β) → offset n d β f < n
    before-cut n d = Evidence.bound (evidence n zero d)

    persist : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace (n + m) q) →
              First n d (take n m q β) → First (n + m) d β
    persist n m d = Evidence.extend (evidence n m d)

    same-offset : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace (n + m) q)
                  (f : First n d (take n m q β)) →
                  offset (n + m) d β (persist n m d β f) ≡ offset n d (take n m q β) f
    same-offset n m d = Evidence.stable (evidence n m d)

    private
      restrict : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace (n + m) q)
                 (f : First (n + m) d β) → offset (n + m) d β f < n → First n d (take n m q β)
      restrict n m d = Evidence.shorten (evidence n m d)

    -- The shorter capture detects exactly the failures whose offset precedes its cut.
    before-extension : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) (β : RC.Trace (n + m) q) →
      First n d (take n m q β) ≃ (Σ[ f ∈ First (n + m) d β ] offset (n + m) d β f < n)
    before-extension {q = q} n m d β = propBiimpl→Equiv (first-is-prop n d (take n m q β))
      (isPropΣ (first-is-prop (n + m) d β) (λ _ → isProp≤))
      (λ f → persist n m d β f , subst (_< n) (sym (same-offset n m d β f)) (before-cut n d (take n m q β) f))
      (λ where (f , lt) → restrict n m d β f lt)
