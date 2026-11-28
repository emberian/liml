{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRawSliceDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×; Σ-cong-equiv-snd; Σ-cong-equiv-fst)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaSyntax as L
import PureLambdaDenotation
import GenerativeMaskDescent as Descent
import GenerativeSupportMask as M
import GenerativeSupportOverlap as Inter

west : ∀ {Γ} (m n : M.Mask Γ) → L.Ren (M.select (Inter.meet m n)) (M.select m)
west M.nil M.nil ()
west (M.mark m false) (M.mark n false) = west m n
west (M.mark m false) (M.mark n true) = west m n
west (M.mark m true) (M.mark n false) v = L.vs (west m n v)
west (M.mark m true) (M.mark n true) = L.liftR (west m n)

east : ∀ {Γ} (m n : M.Mask Γ) → L.Ren (M.select (Inter.meet m n)) (M.select n)
east M.nil M.nil ()
east (M.mark m false) (M.mark n false) = east m n
east (M.mark m false) (M.mark n true) v = L.vs (east m n v)
east (M.mark m true) (M.mark n false) = east m n
east (M.mark m true) (M.mark n true) = L.liftR (east m n)

module Model {ℓ} (Key Ticket : Type ℓ) where
  module D = PureLambdaDenotation.Model Key Ticket using (Env; Val; extend; renEnv)
  private module F = Descent.Fields ℓ using (Slots; Pay; start; add; left; right; glue)

  arities : (Γ : L.Ctx) → F.Slots Γ
  arities L.∅ = F.start
  arities (Γ L.▻ a) = F.add (arities Γ) (D.Val a)

  open-view : ∀ {Γ} (m : M.Mask Γ) → F.Pay (arities Γ) m → D.Env (M.select m)
  open-view M.nil _ ()
  open-view (M.mark m false) (xs , _) = open-view m xs
  open-view (M.mark m true) (xs , x) = D.extend (open-view m xs) x

  close-view : ∀ {Γ} (m : M.Mask Γ) → D.Env (M.select m) → F.Pay (arities Γ) m
  close-view M.nil _ = tt*
  close-view (M.mark m false) ρ = close-view m ρ , tt*
  close-view (M.mark m true) ρ = close-view m (λ v → ρ (L.vs v)) , ρ L.vz

  private
    opened : ∀ {Γ} (m : M.Mask Γ) (ρ : D.Env (M.select m)) → Path (D.Env (M.select m)) (open-view m (close-view m ρ)) ρ
    opened M.nil ρ i ()
    opened (M.mark m false) ρ i v = opened m ρ i v
    opened (M.mark m true) ρ i L.vz = ρ L.vz
    opened (M.mark m true) ρ i (L.vs v) = opened m (λ w → ρ (L.vs w)) i v

    closed : ∀ {Γ} (m : M.Mask Γ) (x : F.Pay (arities Γ) m) → close-view m (open-view m x) ≡ x
    closed M.nil _ = refl
    closed (M.mark m false) (xs , _) i = closed m xs i , tt*
    closed (M.mark m true) (xs , x) i = closed m xs i , x

  chart : ∀ {Γ} (m : M.Mask Γ) → F.Pay (arities Γ) m ≃ D.Env (M.select m)
  chart m = isoToEquiv (iso (open-view m) (close-view m) (opened m) (closed m))

  private
    west-view : ∀ {Γ} (m n : M.Mask Γ) (x : F.Pay (arities Γ) m) →
      Path (D.Env (M.select (Inter.meet m n))) (open-view (Inter.meet m n) (F.left (arities Γ) m n x))
        (D.renEnv (west m n) (open-view m x))
    west-view M.nil M.nil _ i ()
    west-view (M.mark m false) (M.mark n false) x i v = west-view m n (fst x) i v
    west-view (M.mark m false) (M.mark n true) x i v = west-view m n (fst x) i v
    west-view (M.mark m true) (M.mark n false) x i v = west-view m n (fst x) i v
    west-view (M.mark m true) (M.mark n true) x i L.vz = snd x
    west-view (M.mark m true) (M.mark n true) x i (L.vs v) = west-view m n (fst x) i v

    east-view : ∀ {Γ} (m n : M.Mask Γ) (x : F.Pay (arities Γ) n) →
      Path (D.Env (M.select (Inter.meet m n))) (open-view (Inter.meet m n) (F.right (arities Γ) m n x))
        (D.renEnv (east m n) (open-view n x))
    east-view M.nil M.nil _ i ()
    east-view (M.mark m false) (M.mark n false) x i v = east-view m n (fst x) i v
    east-view (M.mark m false) (M.mark n true) x i v = east-view m n (fst x) i v
    east-view (M.mark m true) (M.mark n false) x i v = east-view m n (fst x) i v
    east-view (M.mark m true) (M.mark n true) x i L.vz = snd x
    east-view (M.mark m true) (M.mark n true) x i (L.vs v) = east-view m n (fst x) i v

  module Branches {Γ} (m n : M.Mask Γ) where
    West = D.Env (M.select m)
    East = D.Env (M.select n)
    Shared = D.Env (M.select (Inter.meet m n))
    Union = D.Env (M.select (M.join m n))
    left : West → Shared
    left = D.renEnv (west m n)
    right : East → Shared
    right = D.renEnv (east m n)

    -- The vats can supply unrelated raw environments. No full ambient
    -- origin is an input: a matching path suffices to construct the union.
    glue : Union ≃ Descent.Pullback left right
    glue = invEquiv (chart (M.join m n)) ∙ₑ F.glue (arities Γ) m n
      ∙ₑ Σ-cong-equiv-snd (λ { (x , y) → congEquiv (chart (Inter.meet m n)) ∙ₑ
        pathToEquiv (λ i → Path Shared (west-view m n x i) (east-view m n y i)) })
      ∙ₑ Σ-cong-equiv-fst {B = λ (z : West × East) → Path Shared (left (fst z)) (right (snd z))} (≃-× (chart m) (chart n))

    open Descent.Reconcile left right glue public using (views; residual)

    regraft : (x : West) (y : East) → Path Shared (left x) (right y) → fiber views (x , y)
    regraft x y = invEq (residual x y)
