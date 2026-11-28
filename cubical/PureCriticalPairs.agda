{-# OPTIONS --cubical --safe --guardedness #-}
module PureCriticalPairs where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import DependentSyntax
import PureGeneratedSteps
import PureConversionRepairs
import PureSourceErasure
import PureWeakNormalization as W

module CriticalPairs {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureConversionRepairs.Repairs X F public
  module Dirs = PureGeneratedSteps.At X F
  open Dirs public using (Steps; done; step)
  open Dirs using (simulate; generate)
  open Dirs.Laws using (law-instComp; law-reindex; law-instId; law-instLam)
  open PureSourceErasure.At X F using (erase)

  private
    variable
      D G : Type ℓ

  -- A normal erased spine rules out every nonempty source reduction; the
  -- erasure preserves every old primitive contraction and its reindexings.
  normal-stays : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
                 → W.Normal (erase a) → Steps a b → erase a ≡ erase b
  normal-stays n done = refl
  normal-stays n (step e _) = Empty.rec (n _ (simulate e))

  -- The five options for inst at weak head are identity, composition,
  -- variable, lambda and reduction of the instantiated term.
  no-options : Empty.⊥ ⊎ (Empty.⊥ ⊎ (Empty.⊥ ⊎ (Empty.⊥ ⊎ Empty.⊥))) → Empty.⊥
  no-options (inl e) = e
  no-options (inr (inl e)) = e
  no-options (inr (inr (inl e))) = e
  no-options (inr (inr (inr (inl e)))) = e
  no-options (inr (inr (inr (inr e)))) = e

  -- Both arms are well-typed under the signature at any universe level.
  unit-env : Sub (Unit* {ℓ}) Unit* (λ _ → tt*)
  unit-env = forget

  source left right : Tm (Unit* {ℓ}) (λ _ → Flag) (λ _ → lift true)
  source = inst (inst trueT ident) unit-env
  left   = inst trueT (after ident unit-env)
  right  = inst trueT unit-env

  peak-left : Steps source left
  peak-left = step (law-instComp generate trueT ident unit-env) done

  peak-right : Steps source right
  peak-right = step (law-reindex generate unit-env (law-instId generate trueT)) done

  outer-composite : W.Term → Bool
  outer-composite (W.inst _ (W.after _ _)) = true
  outer-composite _ = false

  no-common-reduct : {u : Unit* {ℓ} → Flag} (z : Tm Unit* (λ _ → Flag) u) →
                     Steps left z → Steps right z → Empty.⊥
  no-common-reduct z l r =
    false≢true (cong outer-composite (normal-stays (λ _ → no-options) r ∙ sym (normal-stays (λ _ → no-options) l)))

  repaired : Conv Unit* left right
  repaired = contract-left-unit trueT unit-env

  bit : Fam (Unit* {ℓ})
  bit _ = Flag
  bit-body : Fam (Σ (Unit* {ℓ}) bit)
  bit-body _ = Flag

  plain-lam elaborated-lam lam-peak :
    Tm (Unit* {ℓ}) (λ _ → Flag → Flag) (λ _ x → x)
  plain-lam = lam {B = bit-body} boolT top
  elaborated-lam = lam {B = bit-body} (tyInst boolT ident)
                       (inst (top {A = bit}) (liftSub {A = bit} ident))
  lam-peak = inst plain-lam ident

  lam-left : Steps lam-peak plain-lam
  lam-left = step (law-instId generate plain-lam) done
  lam-right : Steps lam-peak elaborated-lam
  lam-right = step (law-instLam generate {B = bit-body} boolT top ident) done

  has-reindexed-domain : W.Term → Bool
  has-reindexed-domain (W.lam (W.tyInst _ _) _) = true
  has-reindexed-domain _ = false

  lam-no-common-reduct : {v : Unit* {ℓ} → Flag → Flag}
    (z : Tm (Unit* {ℓ}) (λ _ → Flag → Flag) v) →
    Steps plain-lam z → Steps elaborated-lam z → Empty.⊥
  lam-no-common-reduct z l r =
    false≢true (cong has-reindexed-domain (normal-stays (λ _ e → e) l ∙ sym (normal-stays (λ _ e → e) r)))

  -- Even the Boolean syntax in the empty context precludes a classifier
  -- that always picks a reachable representative of each conversion class.
  -- The output may have any denotation section and need not be irreducible.
  ClosedBit : Type (ℓ-suc ℓ)
  ClosedBit = Σ[ u ∈ (Unit* {ℓ} → Flag) ] Tm Unit* (λ _ → Flag) u

  no-reachable-classifier :
    (nf : ClosedBit → ClosedBit) →
    ((a : ClosedBit) → Steps (snd a) (snd (nf a))) →
    ((a b : ClosedBit) → Conv Unit* (snd a) (snd b) → nf a ≡ nf b) →
    Empty.⊥
  no-reachable-classifier nf path invariant =
    false≢true (cong outer-composite
      (normal-stays (λ _ → no-options) (path r)
       ∙ cong (λ z → erase (snd z)) (sym (invariant l r repaired))
       ∙ sym (normal-stays (λ _ → no-options) (path l))))
    where
    l : ClosedBit
    l = _ , left
    r : ClosedBit
    r = _ , right
