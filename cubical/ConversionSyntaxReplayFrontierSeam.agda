{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontierSeam where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ConversionSyntaxReplayFrontier as Front
import ConversionSyntaxReplayFrontierResidual as Residual
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R
  module LC = HF.Checkpoints S
  module RC = HF.Checkpoints T

  module Lifted {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Lifted B {A = A} {D = D} ValueR using (ProgramR; retR; callR)
    open Front.Between.Lifted S T B {A = A} {D = D} ValueR using (module Sources; module Prefix; First; first-is-prop)
    open Residual.Between.Lifted S T B {A = A} {D = D} ValueR using (peel; append)

    private
      -- The archive supplies a predecessor. Local decidability then supplies
      -- the contraction path from that predecessor to the selected center.
      push : ∀ {i j} {X : Type i} (x : X) (H : X → Type j) → (isContr X ⊎ (X → ⊥)) →
             H x → ((X → ⊥) ⊎ (Σ[ c ∈ isContr X ] H (c .fst)))
      push x H (inr missing) _ = Empty.rec (missing x)
      push x H (inl c) f = inr (c , subst H (sym (c .snd x)) f)

      returned : ∀ {x y s v u} (m : ℕ) (r : ValueR {x} {y} s v u) (tail : RC.Trace m (R.ret u)) →
                 First m (retR r) tail → ⊥
      returned zero r tail f = lower f
      returned (suc m) r tail f = lower f

    prepend : Sources.DecideSources → ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
              (α : LC.Trace n p) (β : RC.Trace n q) (h : Prefix.PrefixR n d α β)
              (tail : RC.Trace m (snd (RC.after n q β))) →
              First m (Prefix.residualR n d α β h) tail → First (n + m) d (append n m q β tail)
    prepend choose zero m d α β h tail f = f
    prepend choose (suc n) m (retR r) α β h tail f = Empty.rec (returned m r tail f)
    prepend choose (suc n) m (callR {h = right} o k) (v , α) (u , β) (t , h) tail f =
      push (v , t) remaining (choose o u) (prepend choose n m (k v u t) α β h tail f)
      where
      remaining : Sources.AnswerSources o u → Type (ℓ-max r₀ e)
      remaining vt = First (n + m) (k (vt .fst) u (vt .snd)) (append n m (right u) β tail)

    residual-failure : Sources.DecideSources → ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
                       (α : LC.Trace n p) (β : RC.Trace n q) (h : Prefix.PrefixR n d α β)
                       (tail : RC.Trace m (snd (RC.after n q β))) →
                       First (n + m) d (append n m q β tail) ≃ First m (Prefix.residualR n d α β h) tail
    residual-failure choose {q = q} n m d α β h tail =
      propBiimpl→Equiv (first-is-prop (n + m) d (append n m q β tail))
                       (first-is-prop m (Prefix.residualR n d α β h) tail)
                       (peel n m d α β h tail) (prepend choose n m d α β h tail)
