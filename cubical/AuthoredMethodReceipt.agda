{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredMethodReceipt where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isSet×; isOfHLevelRespectEquiv)
open import Cubical.Data.Bool using (Bool; isSetBool) renaming (_≟_ to bit?)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂; discreteList)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El

module Scalar (k w a z : Bool) where
  Result = El.Method.Result F.scalar k w a z
  Fields = (k ≡ z) × (Bool × Bool)

  unpack : Result → Fields
  unpack ((t , _) , p , b , _) = p , t , lower b

  build : Fields → Result
  build (p , t , b) = (t , tt*) , p , lift b , sym p

  recover : (r : Result) → build (unpack r) ≡ r
  recover ((t , _) , p , b , law) i = (t , tt*) , p , b , isSetBool z k (sym p) law i

  classify : Result ≃ Fields
  classify = isoToEquiv (iso unpack build (λ _ → refl) recover)

module Packet (k w a z : Bool) where
  Result = El.Method.Result F.packet k w a z

  ticket : Result → Bool
  ticket (((r , t) , _) , _) = t

  build : Bool → Result
  build t = ((z , t) , tt* , tt*) , refl , refl

  -- Every legal reply key comes with its path to z. The other law path
  -- is in Bool as well. Thus only the ticket remains free at this cut.
  recover : (v : Result) → build (ticket v) ≡ v
  recover (((r , t) , _) , p , law) i = ((p (~ i) , t) , tt* , tt*) , forward , reverse
    where
    forward : p (~ i) ≡ z
    forward j = p (~ i ∨ j)
    reverse : z ≡ p (~ i)
    reverse = isProp→PathP (λ j → isSetBool z (p (~ j))) refl law i

  classify : Result ≃ Bool
  classify = isoToEquiv (iso ticket build (λ _ → refl) recover)

private
  read-fields : (s : F.Mode) (k w a z : Bool) → El.Method.Result s k w a z → List Bool
  read-fields F.scalar k w a z ((t , _) , _ , b , _) = z ∷ t ∷ lower b ∷ []
  read-fields F.packet k w a z (((r , t) , _) , _) = z ∷ r ∷ t ∷ []

  read-inj : (s : F.Mode) (k w a z : Bool) (x y : El.Method.Result s k w a z) →
    read-fields s k w a z x ≡ read-fields s k w a z y → x ≡ y
  read-inj F.scalar k w a z x y eq = sym (S.recover x) ∙ cong S.build fields ∙ S.recover y
    where
    module S = Scalar k w a z
    fields : S.unpack x ≡ S.unpack y
    fields i = isSetBool k z (fst (S.unpack x)) (fst (S.unpack y)) i ,
      cons-inj₁ (cons-inj₂ eq) i , cons-inj₁ (cons-inj₂ (cons-inj₂ eq)) i
  read-inj F.packet k w a z x y eq = sym (P.recover x) ∙
    cong P.build (cons-inj₁ (cons-inj₂ (cons-inj₂ eq))) ∙ P.recover y
    where module P = Packet k w a z

  result-set : (s : F.Mode) (k w a z : Bool) → isSet (El.Method.Result s k w a z)
  result-set F.scalar k w a z = isOfHLevelRespectEquiv 2 (invEquiv (Scalar.classify k w a z))
    (isSet× (isProp→isSet (isSetBool k z)) (isSet× isSetBool isSetBool))
  result-set F.packet k w a z = isOfHLevelRespectEquiv 2 (invEquiv (Packet.classify k w a z)) isSetBool

-- Pinning the descriptor keeps its law chart fixed while comparing results.
-- This projection is defined on every inhabitant of the method result type.
module At (s : F.Mode) (k w a : Bool) where
  Result = El.Method.Result s k w a

  read : (z : Bool) → Result z → List Bool
  read = read-fields s k w a

  injective : ∀ z (x y : Result z) → read z x ≡ read z y → x ≡ y
  injective = read-inj s k w a

  ResultIsSet : ∀ z → isSet (Result z)
  ResultIsSet = result-set s k w a

  decide : (z : Bool) → Discrete (Result z)
  decide z x y with discreteList bit? (read z x) (read z y)
  ... | yes p = yes (injective z x y p)
  ... | no apart = no (λ p → apart (cong (read z) p))

-- Words emitted by a terminating body at its declared destination.
delivery-words : (s : F.Mode) (k a t b : Bool) → List Bool
delivery-words F.scalar k a t b = k ∷ t ∷ b ∷ []
delivery-words F.packet k a t b = a ∷ a ∷ t ∷ []

read-delivery : (s : F.Mode) (k w a t b : Bool) →
  At.read s k w a (El.target s k a) (El.packReply s k w a t b) ≡ delivery-words s k a t b
read-delivery F.scalar k w a t b = refl
read-delivery F.packet k w a t b = refl
