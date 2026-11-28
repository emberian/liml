{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaCompare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true) renaming (_≟_ to boolEq)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Maybe.Properties using (discreteMaybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; Discrete→isSet)
open import Agda.Builtin.Equality renaming (_≡_ to _≐_; refl to rfl)
open import PureLambdaSyntax
open import PureLambdaDiscrete using (tyDiscrete; varIndex; varIndex-inj)

private
  variable
    Γ : Ctx
    A : Ty

module Shape where
  ind : ∀ {X : Type} {x y : X} → x ≡ y → x ≐ y
  ind {x = x} p = subst (x ≐_) p rfl

  path : ∀ {X : Type} {x y : X} → x ≐ y → x ≡ y
  path rfl = refl

  -- An application records its hidden argument type. A projection records
  -- the direction and the type of the other, hidden product component.
  data Tree : Type where
    leaf : ℕ → Tree
    unary : Maybe (Bool × Ty) → Tree → Tree
    binary : Maybe Ty → Tree → Tree → Tree

  pattern binder x = unary nothing x
  pattern firstTree B n = unary (just (true , B)) n
  pattern secondTree A n = unary (just (false , A)) n
  pattern pairTree x y = binary nothing x y
  pattern appTree A f x = binary (just A) f x

  mutual
    spine : Ne Γ A → Tree
    spine (head v) = leaf (varIndex v)
    spine (_·_ {A = B} n a) = appTree B (spine n) (tree a)
    spine (firstN {B = B} n) = firstTree B (spine n)
    spine (secondN {A = A} n) = secondTree A (spine n)

    tree : Nf Γ A → Tree
    tree (atomK n) = spine n
    tree (atomT n) = spine n
    tree (abs b) = binder (tree b)
    tree (pairN a b) = pairTree (tree a) (tree b)

  data Match : Tree → Tree → Type where
    leafM : ∀ {i j} → i ≡ j → Match (leaf i) (leaf j)
    unaryM : ∀ {t u x y} → t ≐ u → Match x y → Match (unary t x) (unary u y)
    binaryM : ∀ {t u f g x y} → t ≐ u → Match f g → Match x y →
              Match (binary t f x) (binary u g y)

  self : (t : Tree) → Match t t
  self (leaf i) = leafM refl
  self (unary tag x) = unaryM rfl (self x)
  self (binary tag f x) = binaryM rfl (self f) (self x)

  readPath : {x y : Tree} → x ≡ y → Match x y
  readPath {x} p = subst (Match x) p (self x)

  decide : (x y : Tree) → Dec (Match x y)
  decide (leaf i) (leaf j) with discreteℕ i j
  ... | yes p = yes (leafM p)
  ... | no f = no (λ { (leafM p) → f p })
  decide (leaf _) (unary _ _) = no (λ ())
  decide (leaf _) (binary _ _ _) = no (λ ())
  decide (unary _ _) (leaf _) = no (λ ())
  decide (unary _ _) (binary _ _ _) = no (λ ())
  decide (binary _ _ _) (leaf _) = no (λ ())
  decide (binary _ _ _) (unary _ _) = no (λ ())
  decide (unary t x) (unary u y) with discreteMaybe (discreteΣ boolEq (λ _ → tyDiscrete)) t u | decide x y
  ... | yes p | yes q = yes (unaryM (ind p) q)
  ... | no d | _ = no (λ { (unaryM p _) → d (path p) })
  ... | _ | no d = no (λ { (unaryM _ q) → d q })
  decide (binary t f x) (binary u g y) with discreteMaybe tyDiscrete t u | decide f g | decide x y
  ... | yes p | yes q | yes r = yes (binaryM (ind p) q r)
  ... | no d | _ | _ = no (λ { (binaryM p _ _) → d (path p) })
  ... | _ | no d | _ = no (λ { (binaryM _ q _) → d q })
  ... | _ | _ | no d = no (λ { (binaryM _ _ r) → d r })

  mutual
    spine-inj : (n m : Ne Γ A) → Match (spine n) (spine m) → n ≡ m
    spine-inj (head v) (head w) (leafM p) = cong head (varIndex-inj p)
    spine-inj (n · a) (m · b) (binaryM rfl f x) =
      cong₂ _·_ (spine-inj n m f) (tree-inj a b x)

    spine-inj (firstN n) (firstN m) (unaryM rfl p) = cong firstN (spine-inj n m p)
    spine-inj (firstN n) (secondN m) (unaryM () _)
    spine-inj (secondN n) (firstN m) (unaryM () _)
    spine-inj (secondN n) (secondN m) (unaryM rfl p) = cong secondN (spine-inj n m p)

    tree-inj : (n m : Nf Γ A) → Match (tree n) (tree m) → n ≡ m
    tree-inj (atomK n) (atomK m) c = cong atomK (spine-inj n m c)
    tree-inj (atomT n) (atomT m) c = cong atomT (spine-inj n m c)
    tree-inj (abs b) (abs d) (unaryM rfl p) = cong abs (tree-inj b d p)
    tree-inj (pairN a b) (pairN c d) (binaryM rfl p q) =
      cong₂ pairN (tree-inj a c p) (tree-inj b d q)

open Shape

neDiscrete : Discrete (Ne Γ A)
neDiscrete n m with decide (spine n) (spine m)
... | yes c = yes (spine-inj n m c)
... | no f = no (λ p → f (readPath (cong spine p)))

nfDiscrete : Discrete (Nf Γ A)
nfDiscrete n m with decide (tree n) (tree m)
... | yes c = yes (tree-inj n m c)
... | no f = no (λ p → f (readPath (cong tree p)))

neSet : isSet (Ne Γ A)
neSet = Discrete→isSet neDiscrete

nfSet : isSet (Nf Γ A)
nfSet = Discrete→isSet nfDiscrete
