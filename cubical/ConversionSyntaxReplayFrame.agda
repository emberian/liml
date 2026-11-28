{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrame where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import ResidentProtocol as RP
import HandlerFrontier
import RelationalPlay
import ConversionSyntaxReplayPrefix as Prefix
import ConversionSyntaxReplayPrefixFactor as Factor

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  module Base = RelationalPlay.Between S T
  module LC = HandlerFrontier.Checkpoints S
  module RC = HandlerFrontier.Checkpoints T
  module L = RP.Protocol S
  module R = RP.Protocol T

  module Lifted {e a b z} (B : Base.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → Base.Bridge.WorldR B x y → A x → D y → Type z) where
    open Base.Bridge B
    open Base.Lifted B ValueR
    open Prefix.Between.Lifted S T B ValueR

    open Factor.Between.Lifted S T B ValueR using (Chunks; refine)

    -- Both ends of the comparison are retained together with the world
    -- witness and the particular proof relating the two residual programs.
    Frame : Type program-level
    Frame = Σ[ x ∈ L.World ] Σ[ y ∈ R.World ] Σ[ s ∈ WorldR x y ]
            Σ[ p ∈ L.Program A x ] Σ[ q ∈ R.Program D y ] ProgramR s p q

    frame : ∀ {x y s p q} (n : ℕ) (d : ProgramR {x} {y} s p q)
            (α : LC.Trace n p) (β : RC.Trace n q) → PrefixR n d α β → Frame
    frame {p = p} {q} n d α β h = fst (LC.after n p α) , fst (RC.after n q β) ,
      cutR n d α β h , snd (LC.after n p α) , snd (RC.after n q β) , residualR n d α β h

    recapture : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
                (α : LC.Trace (n + m) p) (β : RC.Trace (n + m) q) → Chunks n m d α β → Frame
    recapture {p = p} {q} n m d α β (h , t) =
      let a = LC.refine n m p .fst α
          b = RC.refine n m q .fst β
      in frame m (residualR n d (fst a) (fst b) h) (snd a) (snd b) t

    same-frame : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q)
                 (α : LC.Trace (n + m) p) (β : RC.Trace (n + m) q) (h : PrefixR (n + m) d α β) →
      frame (n + m) d α β h ≡ recapture n m d α β (refine n m d α β .fst h)
    same-frame zero m d α β h = refl
    same-frame (suc n) zero (retR _) α β h = refl
    same-frame (suc n) (suc m) (retR _) α β h = refl
    same-frame (suc n) zero (callR o k) (v , α) (u , β) (t , h) =
      same-frame n zero (k v u t) α β h
    same-frame (suc n) (suc m) (callR o k) (v , α) (u , β) (t , h) =
      same-frame n (suc m) (k v u t) α β h
