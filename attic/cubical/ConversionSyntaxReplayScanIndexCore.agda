{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayScanIndexCore where

open import Cubical.Foundations.Prelude using (Type; Σ-syntax; _,_; fst; snd; lower)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
import ResidentProtocol as RP
import RelationalPlay as R
import HandlerFrontier as H
import ConversionSyntaxReplayFrontier as F

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  private
    module L = RP.Protocol S using (World; Answer)
    module Q = RP.Protocol T using (World; Answer; next; Program; call)
    module RC = H.Checkpoints T using (Trace)
    module P = R.Between S T using (Bridge; module Bridge; module Lifted)
  module Along {e a b z t} (B : P.Bridge e) {A : L.World → Type a} {D : Q.World → Type b}
          (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z)
          (At : ∀ {y} (i n : ℕ) (q : Q.Program D y) → RC.Trace n q → Type t) where
    open P.Bridge B using (CommandR; AnswerR)
    private
      module Fst = F.Between.Lifted S T B {A = A} {D = D} ValueR using (First; offset)
      module Terms = P.Lifted B {A = A} {D = D} ValueR using (ProgramR; retR; callR)

    -- The observer depends only on the actual right-hand archive. Its two
    -- laws record an absent source here or pass over a witnessed answer.
    module With
      (now : ∀ {x y s c d} (op : CommandR {x} {y} s c d) (n : ℕ)
        (k : (u : Q.Answer y d) → Q.Program D (Q.next y d u)) (u : Q.Answer y d) (β : RC.Trace n (k u)) →
        ((Σ[ v ∈ L.Answer x c ] AnswerR op v u) → ⊥) → At zero (suc n) (Q.call d k) (u , β))
      (step : ∀ {x y s c d} (op : CommandR {x} {y} s c d) (n i : ℕ)
        (k : (u : Q.Answer y d) → Q.Program D (Q.next y d u)) (v : L.Answer x c) (u : Q.Answer y d)
        (β : RC.Trace n (k u)) → AnswerR op v u → At i n (k u) β →
        At (suc i) (suc n) (Q.call d k) (u , β)) where

      find : ∀ {x y s p q} (n : ℕ) (d : Terms.ProgramR {x} {y} s p q) (β : RC.Trace n q)
           (f : Fst.First n d β) → At (Fst.offset n d β f) n q β
      find zero d β f = Empty.rec (lower f)
      find (suc n) (Terms.retR _) β f = Empty.rec (lower f)
      find (suc n) (Terms.callR {h = k} op t) (u , β) (inl missing) = now op n k u β missing
      find (suc n) (Terms.callR {h = k} op t) (u , β) (inr (((v , r) , unique) , later)) =
        step op n (Fst.offset n (t v u r) β later) k v u β r (find n (t v u r) β later)
