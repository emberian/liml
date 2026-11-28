{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredPinnedBehavior where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing) renaming (rec to maybe)
open import Cubical.Data.Maybe.Properties using (just-inj)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import AuthoredReceiptReadout as Read
import InternalOperationResident as Resident

open Resident.Example using (module M; module P; query)

-- Endpoints at a fixed authored interface, before packing the descriptor
-- with its evidence. A scalar returns at the captured key; a packet at
-- the argument it returns as its first response field.
data Pinned : Bool → Type where
  scalarAt : (key call arg ticket badge : Bool) → Pinned key
  packetAt : (key call arg ticket : Bool) → Pinned arg

private
  fields : ∀ {z} → Pinned z → List Bool
  fields (scalarAt k w a t b) = false ∷ k ∷ w ∷ a ∷ t ∷ b ∷ []
  fields (packetAt k w a t) = true ∷ k ∷ w ∷ a ∷ t ∷ []

pinnedRead : ∀ {z} → Pinned z → List Bool
pinnedRead {z} r = z ∷ fields r

forget : ∀ {z} → Pinned z → M.Receipt z
forget (scalarAt k w a t b) =
  El.descriptor F.scalar k , w , El.argument F.scalar k w a , El.packReply F.scalar k w a t b
forget (packetAt k w a t) =
  El.descriptor F.packet k , w , El.argument F.packet k w a , El.packReply F.packet k w a t false

private
  check-index : ∀ {A : Type} → Bool → Bool → A → Maybe A
  check-index false false x = just x
  check-index true true x = just x
  check-index _ _ _ = nothing

  index-refl : ∀ {A : Type} (z : Bool) (x : A) → check-index z z x ≡ just x
  index-refl true _ = refl
  index-refl false _ = refl

  read-fields : (z : Bool) → List Bool → Maybe (Pinned z)
  read-fields z (false ∷ k ∷ w ∷ a ∷ t ∷ b ∷ []) = check-index z k (scalarAt z w a t b)
  read-fields z (true ∷ k ∷ w ∷ a ∷ t ∷ []) = check-index z a (packetAt k w z t)
  read-fields _ _ = nothing

  fields-exact : ∀ {z} (r : Pinned z) → read-fields z (fields r) ≡ just r
  fields-exact r@(scalarAt k w a t b) = index-refl k r
  fields-exact r@(packetAt k w a t) = index-refl a r

  uncons : List Bool → List Bool
  uncons [] = []
  uncons (_ ∷ xs) = xs

pinned-read-injective : ∀ {z} (p q : Pinned z) → pinnedRead p ≡ pinnedRead q → p ≡ q
pinned-read-injective {z} p q path = just-inj p q
  (sym (fields-exact p) ∙ cong (λ ws → read-fields z (uncons ws)) path ∙ fields-exact q)

-- The wire transformation validates the repeated endpoint and arity before
-- reading the actual public receipt. In particular scalar evidence and the
-- packet's returned key follow different layouts.
forgetWords : List Bool → Maybe (List Bool)
forgetWords [] = nothing
forgetWords (z ∷ ws) = maybe nothing (λ r → Read.read (forget r)) (read-fields z ws)

forget-read : ∀ {z} (r : Pinned z) → forgetWords (pinnedRead r) ≡ Read.read (forget r)
forget-read r = cong (maybe nothing (λ p → Read.read (forget p))) (fields-exact r)

terminal : (s : F.Mode) (k w a t b : Bool) → Pinned (El.target s k a)
terminal F.scalar = scalarAt
terminal F.packet k w a t _ = packetAt k w a t

pinnedMethod : ∀ {n} (s : F.Mode) (k call a : Bool) →
  F.Method n → F.Env n → (w : Bool) → P.Program Pinned w
pinnedMethod s k call a (F.askM c m) γ w = P.call (El.request c γ) λ r →
  pinnedMethod s k call a m (El.post γ r) (fst (El.request c γ))
pinnedMethod s k call a (F.ifM b m l) γ w with F.read b γ
... | true = pinnedMethod s k call a m γ w
... | false = pinnedMethod s k call a l γ w
pinnedMethod s k call a (F.deliver tag t b) γ w =
  P.call (query (F.read tag γ) (El.target s k a)) λ r →
    P.ret (terminal s k call a (F.read t (El.post γ r)) (F.read b (El.post γ r)))

pinned : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → P.Program Pinned w
pinned (F.offer s key arg m) γ w =
  pinnedMethod s (F.read key γ) w (F.read arg γ) m (F.push (F.read arg γ) (F.push w γ)) w
pinned (F.askP c p) γ w = P.call (El.request c γ) λ r →
  pinned p (El.post γ r) (fst (El.request c γ))
pinned (F.ifP b p q) γ w with F.read b γ
... | true = pinned p γ w
... | false = pinned q γ w

forget-method : ∀ {n} (s : F.Mode) (k call a : Bool) (m : F.Method n) (γ : F.Env n) (w : Bool) →
  P.bind (pinnedMethod s k call a m γ w) (λ z r → P.ret (forget r)) ≡
  P.bind (El.Method.interpret s k call a m γ w) (λ z rr →
    P.ret (El.descriptor s k , call , El.argument s k call a , rr))
forget-method s k call a (F.askM c m) γ w i = P.call (El.request c γ) λ r →
  forget-method s k call a m (El.post γ r) (fst (El.request c γ)) i
forget-method s k call a (F.ifM b m l) γ w with F.read b γ
... | true = forget-method s k call a m γ w
... | false = forget-method s k call a l γ w
forget-method F.scalar k call a (F.deliver tag t b) γ w = refl
forget-method F.packet k call a (F.deliver tag t b) γ w = refl

forget-exact : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) →
  P.bind (pinned p γ w) (λ z r → P.ret (forget r)) ≡ El.dispatch-semantics p γ w
forget-exact (F.offer F.scalar k a m) γ w =
  forget-method F.scalar (F.read k γ) w (F.read a γ) m (F.push (F.read a γ) (F.push w γ)) w
forget-exact (F.offer F.packet k a m) γ w =
  forget-method F.packet (F.read k γ) w (F.read a γ) m (F.push (F.read a γ) (F.push w γ)) w
forget-exact (F.askP c p) γ w i = P.call (El.request c γ) λ r →
  forget-exact p (El.post γ r) (fst (El.request c γ)) i
forget-exact (F.ifP b p q) γ w with F.read b γ
... | true = forget-exact p γ w
... | false = forget-exact q γ w
