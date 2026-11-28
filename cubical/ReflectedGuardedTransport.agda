{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedTransport where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (isSetBool)
import ReflectedRelationBase
import ReflectedGuardedModel
import ReflectedOpenGuardCompletion

module For {ℓ m} (Name : Type ℓ) (Edge : Name → Name → Type ℓ)
    (ground : ReflectedRelationBase.Over.Ground Name Edge m) where
  module D = ReflectedGuardedModel.For Name Edge ground
  module E = D.E
  module G = D.G
  module B = D.B
  module M = D.M
  module P = D.P
  module T = ReflectedOpenGuardCompletion.For.At Name Edge ground
  open G.O.S

  -- A guard evaluator may make its own choice of equality proof at a
  -- literal. Bool is a set, so those choices produce coherent squares.
  record Reader : Type (ℓ-max ℓ m) where
    field
      value : ∀ {Γ} → G.Test Γ → M.Env Γ → Bool
      literal : ∀ {Γ Δ} (b : Bool) (σ : Sub Δ Γ) (δ : M.Env Δ) →
        value (G.observe G.here (bit b) σ) δ ≡ b

  abstract
    transported : ∀ {Γ} → G.Test Γ → M.Env Γ → Bool
    transported = T.completed-test

    transported-value : ∀ {Γ} (t : G.Test Γ) (γ : M.Env Γ) → transported t γ ≡ T.completed-test t γ
    transported-value t γ = refl

    reads : ∀ {Γ} (t : G.Test Γ) (γ : M.Env Γ) → transported t γ ≡ B.test t γ
    reads = T.test-agreement

  lookup transport-at-cut : Reader
  Reader.value lookup = B.test
  Reader.literal lookup b σ δ = refl
  Reader.value transport-at-cut = transported
  Reader.literal transport-at-cut b σ δ = reads (G.observe G.here (bit b) σ) δ

  abstract
    ext : (l r : Reader) →
      (∀ {Γ} (t : G.Test Γ) (γ : M.Env Γ) → Reader.value l t γ ≡ Reader.value r t γ) → l ≡ r
    Reader.value (ext l r h i) t γ = h t γ i
    Reader.literal (ext l r h i) b σ δ =
      isProp→PathP (λ j → isSetBool (h (G.observe G.here (bit b) σ) δ j) b)
        (Reader.literal l b σ δ) (Reader.literal r b σ δ) i

    read-same : transport-at-cut ≡ lookup
    read-same = ext transport-at-cut lookup reads

  execute : (s : Reader) → ∀ {Γ x a} → E.Command Γ x a → (γ : M.Env Γ) →
    P.Program (λ z → M.El a (γ , z)) (M.val-key x γ)
  execute s (E.ret v) γ = P.ret (M.val v γ)
  execute s (E.ask q w r k) γ = P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v))
                                      (λ v → execute s k (γ , v))
  execute s (E.test b l r) γ = G.choose (Reader.value s b γ) (execute s l γ) (execute s r γ)
  execute s (E.yes σ l r i) γ =
    G.choose (Reader.literal s true σ γ i) (execute s l γ) (execute s r γ)
  execute s (E.no σ l r i) γ =
    G.choose (Reader.literal s false σ γ i) (execute s l γ) (execute s r γ)

  fast : ∀ {Γ x a} (c : E.Command Γ x a) (γ : M.Env Γ) → execute lookup c γ ≡ D.exec c γ
  fast (E.ret v) γ = refl
  fast (E.ask q w r k) γ i =
    P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → fast k (γ , v) i)
  fast (E.test b l r) γ i = G.choose (B.test b γ) (fast l γ i) (fast r γ i)
  fast (E.yes σ l r j) γ = fast l γ
  fast (E.no σ l r j) γ = fast r γ

  -- Run the emitted program by transporting old terms along the newly
  -- adjoined type paths at the receiving cut before testing them.
  proper-evaluation : ∀ {Γ x a} (c : E.Command Γ x a) (γ : M.Env Γ) →
    execute transport-at-cut c γ ≡ D.exec c γ
  proper-evaluation c γ = (λ i → execute (read-same i) c γ) ∙ fast c γ
