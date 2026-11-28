{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaCompare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; Discrete→isSet)
open import Agda.Builtin.Equality renaming (_≡_ to _≐_; refl to rfl)
open import PureLambdaSyntax
open import PureLambdaDiscrete using (tyDiscrete; varIndex; varIndex-inj)

private
  variable
    Γ : Ctx
    A : Ty

  ind : ∀ {X : Type} {x y : X} → x ≡ y → x ≐ y
  ind {x = x} p = subst (x ≐_) p rfl

  path : ∀ {X : Type} {x y : X} → x ≐ y → x ≡ y
  path rfl = refl

  -- The application tag records the argument type hidden by the result type.
  -- The outer type of an abstraction already determines its argument type.
  data Tree : Type where
    leaf : ℕ → Tree
    branch : Ty → Tree → Tree → Tree
    binder : Tree → Tree

  mutual
    spine : Ne Γ A → Tree
    spine (head v) = leaf (varIndex v)
    spine (_·_ {A = B} n a) = branch B (spine n) (tree a)

    tree : Nf Γ A → Tree
    tree (atomK n) = spine n
    tree (atomT n) = spine n
    tree (abs b) = binder (tree b)

  data Match : Tree → Tree → Type where
    leafM : ∀ {i j} → i ≡ j → Match (leaf i) (leaf j)
    branchM : ∀ {A B f g x y} → A ≐ B → Match f g → Match x y →
              Match (branch A f x) (branch B g y)
    binderM : ∀ {x y} → Match x y → Match (binder x) (binder y)

  self : (t : Tree) → Match t t
  self (leaf i) = leafM refl
  self (branch A f x) = branchM rfl (self f) (self x)
  self (binder b) = binderM (self b)

  readPath : {x y : Tree} → x ≡ y → Match x y
  readPath {x} p = subst (Match x) p (self x)

  decide : (x y : Tree) → Dec (Match x y)
  decide (leaf i) (leaf j) with discreteℕ i j
  ... | yes p = yes (leafM p)
  ... | no f = no (λ { (leafM p) → f p })
  decide (leaf _) (branch _ _ _) = no (λ ())
  decide (leaf _) (binder _) = no (λ ())
  decide (branch _ _ _) (leaf _) = no (λ ())
  decide (branch _ _ _) (binder _) = no (λ ())
  decide (branch A f x) (branch B g y) with tyDiscrete A B | decide f g | decide x y
  ... | yes p | yes q | yes r = yes (branchM (ind p) q r)
  ... | no d | _ | _ = no (λ { (branchM p _ _) → d (path p) })
  ... | _ | no d | _ = no (λ { (branchM _ q _) → d q })
  ... | _ | _ | no d = no (λ { (branchM _ _ r) → d r })
  decide (binder _) (leaf _) = no (λ ())
  decide (binder _) (branch _ _ _) = no (λ ())
  decide (binder x) (binder y) with decide x y
  ... | yes p = yes (binderM p)
  ... | no f = no (λ { (binderM p) → f p })

  mutual
    spine-inj : (n m : Ne Γ A) → Match (spine n) (spine m) → n ≡ m
    spine-inj (head v) (head w) (leafM p) = cong head (varIndex-inj p)
    spine-inj (n · a) (m · b) (branchM rfl f x) =
      cong₂ _·_ (spine-inj n m f) (tree-inj a b x)

    tree-inj : (n m : Nf Γ A) → Match (tree n) (tree m) → n ≡ m
    tree-inj (atomK n) (atomK m) c = cong atomK (spine-inj n m c)
    tree-inj (atomT n) (atomT m) c = cong atomT (spine-inj n m c)
    tree-inj (abs b) (abs d) (binderM p) = cong abs (tree-inj b d p)

neDiscrete : Discrete (Ne Γ A)
neDiscrete n m with decide (spine n) (spine m)
... | yes c = yes (spine-inj n m c)
... | no f = no (λ p → f (readPath (cong spine p)))

nfDiscrete : Discrete (Nf Γ A)
nfDiscrete n m with decide (tree n) (tree m)
... | yes c = yes (tree-inj n m c)
... | no f = no (λ p → f (readPath (cong tree p)))

nfSet : isSet (Nf Γ A)
nfSet = Discrete→isSet nfDiscrete
