{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRegraftClocks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc)
open import Cubical.Foundations.Transport using (substInPaths)
open import Cubical.Data.Sigma.Base using (_×_)
import GenerativeMaskDescent as Descent
import GenerativeUnpinnedCapture
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
open import GenerativeSupportClosure using (Closed)

module Replay {ℓ} {U W E S : Type ℓ} (l : W → S) (r : E → S) (glue : U ≃ Descent.Pullback l r) where
  private module J = Descent.Reconcile l r glue using (views; residual)
  Pair = W × E
  Merge = fiber J.views
  Captured = Σ Pair Merge
  Shared : Pair → Type ℓ
  Shared (w , e) = l w ≡ r e

  observe : (z : Pair) → Merge z → Shared z
  observe (w , e) = fst (J.residual w e)

  -- Keep the actual union world. The caller's new view has a new
  -- ancestry trace, formed by appending the two branch clock motions.
  carry : {a b : Pair} → a ≡ b → Merge a → Merge b
  carry p (u , landed) = u , landed ∙ p

  record-line : {a b : Pair} (p : a ≡ b) (m : Merge a) → Path Captured (a , m) (b , carry p m)
  record-line p (u , landed) i = p i , u , compPath-filler landed p i

  composed : {a b c : Pair} (p : a ≡ b) (q : b ≡ c) (m : Merge a) → carry (p ∙ q) m ≡ carry q (carry p m)
  composed p q (u , landed) i = u , assoc landed p q i

  observed : {a b : Pair} (p : a ≡ b) (m : Merge a) →
    observe b (carry p m) ≡ sym (cong (λ x → l (fst x)) p) ∙ observe a m ∙ cong (λ x → r (snd x)) p
  observed {a} {b} p m = sym (fromPathP (λ i → observe (p i) (snd (record-line p m i)))) ∙
    substInPaths (λ x → l (fst x)) (λ x → r (snd x)) p (observe a m)

  module Move {w w′ : W} {e e′ : E} (west : w ≡ w′) (east : e ≡ e′) (m : Merge (w , e)) where
    track : Path Pair (w , e) (w′ , e′)
    track i = west i , east i
    compared : observe (w′ , e′) (carry track m) ≡ sym (cong l west) ∙ observe (w , e) m ∙ cong r east
    compared = observed track m

  -- Any *dependent* downstream reader can act on the new record of
  -- origin. It may inspect the stored projections and their paths.
  module Reader {j} (Result : Captured → Type j) (run : (z : Captured) → Result z) where
    follows : {a b : Pair} (p : a ≡ b) (m : Merge a) →
      PathP (λ i → Result (record-line p m i)) (run (a , m)) (run (b , carry p m))
    follows p m i = run (record-line p m i)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module Join = GenerativeUnpinnedCapture.Model Key Ticket Answers using (module Branches)
  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    private module J = Join.Branches s m n h k using (left; right; glue)
    open Replay J.left J.right J.glue public
