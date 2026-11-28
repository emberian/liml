{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeConcurrentKeyTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T

private variable
  Γ : L.Ctx
  a b : L.Ty
  p q : List ℕ

-- Incomparable term positions have a first differing binary child.
-- No top-level contraction is independent of an interior contraction.
data Apart : List ℕ → List ℕ → Type where
  left-right : ∀ {p q} → Apart (0 ∷ p) (1 ∷ q)
  right-left : ∀ {p q} → Apart (1 ∷ p) (0 ∷ q)
  below : ∀ {p q n} → Apart p q → Apart (n ∷ p) (n ∷ q)

apart-different : Apart p q → p ≡ q → ⊥
apart-different left-right eq = znots (cons-inj₁ eq)
apart-different right-left eq = znots (sym (cons-inj₁ eq))
apart-different (below h) eq = apart-different h (cons-inj₂ eq)

Corner : ∀ {Γ a} → List ℕ → List ℕ → N.ExprCode Γ a → N.ExprCode Γ a → Type
Corner {Γ} {a} p q x y = Σ[ z ∈ N.ExprCode Γ a ] K.Step q x z × K.Step p y z

private
  under : ∀ {Γ Δ a b p q n} (context : N.ExprCode Γ a → N.ExprCode Δ b)
    (weak : ∀ {r v w} → K.Step r v w → K.Step (n ∷ r) (context v) (context w))
    {x y} → Corner p q x y → Corner (n ∷ p) (n ∷ q) (context x) (context y)
  under f weak (z , l , r) = f z , weak l , weak r

-- After either step the other's original address is still valid, and the
-- two paths end at exactly the same annotated term. The proof never
-- reduces the surrounding context or commutes overlapping redexes.
commute : ∀ {x y z : N.ExprCode Γ a} → Apart p q → K.Step p x y → K.Step q x z → Corner p q y z
commute left-right (K.function l) (K.argument r) = _ , K.argument r , K.function l
commute left-right (K.left l) (K.right r) = _ , K.right r , K.left l
commute right-left (K.argument l) (K.function r) = _ , K.function r , K.argument l
commute right-left (K.right l) (K.left r) = _ , K.left r , K.right l
commute (below h) (K.lambda {A = A} l) (K.lambda r) = under (N.lamC A) K.lambda (commute h l r)
commute (below h) (K.function {z = arg} l) (K.function r) = under (λ f → N.appC f arg) K.function (commute h l r)
commute (below h) (K.argument {f = f} l) (K.argument r) = under (N.appC f) K.argument (commute h l r)
commute (below h) (K.left {B = B} {z = v} l) (K.left r) = under (λ u → N.pairC B u v) K.left (commute h l r)
commute (below h) (K.right {B = B} {z = v} l) (K.right r) = under (N.pairC B v) K.right (commute h l r)
commute (below h) (K.first l) (K.first r) = under N.firstC K.first (commute h l r)
commute (below h) (K.second l) (K.second r) = under N.secondC K.second (commute h l r)
commute (below h) (K.ascribe {F = F} l) (K.ascribe r) = under (λ v → N.asC v F) K.ascribe (commute h l r)

module Join {x y z : N.ExprCode Γ a} (h : Apart p q) (first : K.Step p x y) (second : K.Step q x z) where
  private square = commute h first second
  merged = fst square
  left-stops = T.stop p (T.code y) ∷ T.stop q (T.code merged) ∷ []
  right-stops = T.stop q (T.code z) ∷ T.stop p (T.code merged) ∷ []

  left-history : T.Steps left-stops x merged
  left-history = T.more first refl (T.more (fst (snd square)) refl T.done)

  right-history : T.Steps right-stops x merged
  right-history = T.more second refl (T.more (snd (snd square)) refl T.done)

  -- A common suspended tail replays on both histories and cannot cause
  -- them to lose their different earlier addresses, even at the same cut.
  resume : ∀ {later w} → T.Steps later merged w →
    T.Steps (left-stops ++ later) x w × T.Steps (right-stops ++ later) x w
  resume tail = T.append left-history tail , T.append right-history tail

  distinct : (left-tail right-tail : List T.Stop) →
    left-stops ++ left-tail ≡ right-stops ++ right-tail → ⊥
  distinct _ _ eq = apart-different h (cong T.Stop.occurrence (cons-inj₁ eq))
