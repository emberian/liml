{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontierResidual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReplayFrontier as Front
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

module Join {w c r a} (T : RP.Signature w c r) (D : RP.Signature.World T → Type a) where
  module R = RP.Protocol T
  module RC = HF.Checkpoints T

  append : ∀ {y} (n m : ℕ) (q : R.Program D y) (β : RC.Trace n q) →
           RC.Trace m (snd (RC.after n q β)) → RC.Trace (n + m) q
  append zero m q β tail = tail
  append (suc n) m (R.ret _) β tail = tt*
  append (suc n) m (R.call _ k) (u , β) tail = u , append n m (k u) β tail

  -- Compare the explicit gluing above with the checkpoint library's cut.
  -- This path also tracks the dependent suffix when the prefix varies.
  refine-append : ∀ {y} (n m : ℕ) (q : R.Program D y) (β : RC.Trace n q)
                  (tail : RC.Trace m (snd (RC.after n q β))) →
                  RC.refine n m q .fst (append n m q β tail) ≡ (β , tail)
  refine-append zero m q β tail = refl
  refine-append (suc n) zero (R.ret _) β tail = refl
  refine-append (suc n) (suc m) (R.ret _) β tail = refl
  refine-append (suc n) m (R.call _ k) (u , β) tail i =
    let s , t = refine-append n m (k u) β tail i in (u , s) , t

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module P = RelationalPlay.Between S T
  module L = P.L
  module R = P.R
  module LC = HF.Checkpoints S
  module RC = HF.Checkpoints T

  module Lifted {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Lifted B {A = A} {D = D} ValueR using (ProgramR; retR; callR)
    open Front.Between.Lifted S T B {A = A} {D = D} ValueR using (First; module Sources; module Prefix; offset; first-is-prop)
    open Join T D using (append; refine-append) public

    private
      through : ∀ {i j} {X : Type i} (x : X) (H : X → Type j) →
                ((X → ⊥) ⊎ (Σ[ c ∈ isContr X ] H (c .fst))) → H x
      through x H (inl no) = Empty.rec (no x)
      through x H (inr (c , f)) = subst H (c .snd x) f

    -- If an archived prefix has a matching old run, every later failure
    -- is measured in the residual at *that* evidence-carrying cut. Distinct
    -- predecessor witnesses for a reply meet along the origin contraction.
    peel : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
           (α : LC.Trace n p) (β : RC.Trace n q) (h : Prefix.PrefixR n d α β)
           (tail : RC.Trace m (snd (RC.after n q β))) →
           First (n + m) d (append n m q β tail) → First m (Prefix.residualR n d α β h) tail
    peel zero m d α β h tail f = f
    peel (suc n) m (retR _) α β h tail f = Empty.rec (lower f)
    peel (suc n) m (callR {h = right} o k) (v , α) (u , β) (t , h) tail f =
      peel n m (k v u t) α β h tail (through (v , t) remaining f)
      where
      remaining : Sources.AnswerSources o u → _
      remaining vt = First (n + m) (k (vt .fst) u (vt .snd)) (append n m (right u) β tail)

