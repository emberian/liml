{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseCut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*; rec*)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Agda.Builtin.Nat using (_==_)
open import ReplyUniverse
open import ReplyUniverseTyping using (Formed; returnT; readT; splitT)
import ReplyUniverseProtocol as R

module At {e} (J : ℕ → ℕ → ℕ → Type e) where
  module M = R.Model J
  module C = M.C

  -- A closed receipt consumes exactly the supplied chronological words.
  -- This judgment mentions source and cut independently of the typed run.
  Complete : Program → Words → Words → Type e
  Complete (yield A t) vs [] = C.SupportedTy A × C.Supported t
  Complete (yield _ _) vs (_ ∷ _) = ⊥*
  Complete (read _ _) vs [] = ⊥*
  Complete (read A k) vs (v ∷ xs) =
    C.SupportedTy A × C.Evidence (address A vs) v × Complete k (v ∷ vs) xs
  Complete (branch a b p q) vs xs with eval a vs == eval b vs
  ... | true = C.Supported a × C.Supported b × Complete p vs xs
  ... | false = C.Supported a × C.Supported b × Complete q vs xs

  read-out : ∀ {Γ p} (d : Formed Γ p) vs E xs →
    M.Reasons (M.run d vs E) xs → Complete p vs xs
  read-out (returnT _ _) vs E [] (a , h , _) = a , h
  read-out (returnT _ _) vs E (v ∷ xs) (_ , _ , bad) = bad
  read-out (readT _ _) vs E [] (_ , bad) = bad
  read-out (readT _ k) vs E (v ∷ xs) (a , h , more) = a , h , read-out k (v ∷ vs) (E , h) xs more
  read-out (splitT {a = a} {b = b} _ _ p q) vs E xs h with eval a vs == eval b vs
  ... | true = fst h , fst (snd h) , read-out p vs E xs (snd (snd h))
  ... | false = fst h , fst (snd h) , read-out q vs E xs (snd (snd h))

  realize : ∀ {Γ p} (d : Formed Γ p) vs E xs →
    Complete p vs xs → M.Reasons (M.run d vs E) xs
  realize (returnT _ _) vs E [] (a , t) = a , t , tt*
  realize (returnT _ _) vs E (_ ∷ _) bad = rec* bad
  realize (readT _ _) vs E [] bad = rec* bad
  realize (readT _ k) vs E (v ∷ xs) (a , h , more) = a , h , realize k (v ∷ vs) (E , h) xs more
  realize (splitT {a = a} {b = b} _ _ p q) vs E xs h with eval a vs == eval b vs
  ... | true = fst h , fst (snd h) , realize p vs E xs (snd (snd h))
  ... | false = fst h , fst (snd h) , realize q vs E xs (snd (snd h))

  private
    recheck : ∀ {Γ p} (d : Formed Γ p) vs E xs (h : Complete p vs xs) → read-out d vs E xs (realize d vs E xs h) ≡ h
    recheck (returnT _ _) vs E [] h = refl
    recheck (returnT _ _) vs E (_ ∷ _) bad = rec* bad
    recheck (readT _ _) vs E [] bad = rec* bad
    recheck (readT _ k) vs E (v ∷ xs) (a , h , more) i = a , h , recheck k _ (E , h) xs more i
    recheck (splitT {a = a} {b = b} _ _ p q) vs E xs h with eval a vs == eval b vs
    ... | true = λ i → fst h , fst (snd h) , recheck p vs E xs (snd (snd h)) i
    ... | false = λ i → fst h , fst (snd h) , recheck q vs E xs (snd (snd h)) i

    restore : ∀ {Γ p} (d : Formed Γ p) vs E xs (h : M.Reasons (M.run d vs E) xs) → realize d vs E xs (read-out d vs E xs h) ≡ h
    restore (returnT _ _) vs E [] h = refl
    restore (returnT _ _) vs E (_ ∷ _) (_ , _ , bad) = rec* bad
    restore (readT _ _) vs E [] (_ , bad) = rec* bad
    restore (readT _ k) vs E (v ∷ xs) (a , h , more) i = a , h , restore k _ (E , h) xs more i
    restore (splitT {a = a} {b = b} _ _ p q) vs E xs h with eval a vs == eval b vs
    ... | true = λ i → fst h , fst (snd h) , restore p vs E xs (snd (snd h)) i
    ... | false = λ i → fst h , fst (snd h) , restore q vs E xs (snd (snd h)) i

  at-prefix : ∀ {Γ p} (d : Formed Γ p) vs E xs → M.Reasons (M.run d vs E) xs ≃ Complete p vs xs
  at-prefix d vs E xs = isoToEquiv (iso (read-out d vs E xs) (realize d vs E xs) (recheck d vs E xs) (restore d vs E xs))

  module Decide (membership : ∀ r k v → Dec (J r k v)) where
    pair : ∀ {a b} {A : Type a} {B : Type b} → Dec A → Dec B → Dec (A × B)
    pair (no f) _ = no (λ e → f (fst e))
    pair (yes _) (no g) = no (λ e → g (snd e))
    pair (yes h) (yes k) = yes (h , k)

    term : ∀ t → Dec (C.Supported t)
    term (var _) = yes tt*
    term (lit _) = yes tt*
    term (known r k v) = membership r k v
    term (add a b) = pair (term a) (term b)
    term (bind a b) = pair (term a) (term b)
    term (seal r k v) = pair (term r) (pair (term k) (term v))

    type : ∀ A → Dec (C.SupportedTy A)
    type RNat = yes tt*
    type (RGround r k) = pair (term r) (term k)

    entry : ∀ A v → Dec (C.Evidence A v)
    entry nat v = yes tt*
    entry (ground r k) v = membership r k v

    needs : ∀ p vs → Dec (C.Needs p vs)
    needs (yield A t) vs = pair (type A) (term t)
    needs (read A _) vs = type A
    needs (branch a b p q) vs with eval a vs == eval b vs
    ... | true = pair (term a) (pair (term b) (needs p vs))
    ... | false = pair (term a) (pair (term b) (needs q vs))

    prefix : ∀ p vs xs → Dec (C.Accepted p vs xs)
    prefix p vs [] = yes tt*
    prefix p vs (v ∷ xs) with peek p vs
    ... | value _ _ = no lower
    ... | await A k = pair (needs p vs) (pair (entry (address A vs) v) (prefix k (v ∷ vs) xs))

    complete : ∀ p vs xs → Dec (Complete p vs xs)
    complete (yield A t) vs [] = pair (type A) (term t)
    complete (yield _ _) vs (_ ∷ _) = no lower
    complete (read _ _) vs [] = no lower
    complete (read A k) vs (v ∷ xs) = pair (type A) (pair (entry (address A vs) v) (complete k (v ∷ vs) xs))
    complete (branch a b p q) vs xs with eval a vs == eval b vs
    ... | true = pair (term a) (pair (term b) (complete p vs xs))
    ... | false = pair (term a) (pair (term b) (complete q vs xs))

    receive : ∀ {Γ p} (d : Formed Γ p) vs E xs → Maybe (M.P.Play (M.run d vs E))
    receive {p = p} d vs E xs with complete p vs xs
    ... | no _ = nothing
    ... | yes h = just (M.replay (M.run d vs E) xs (realize d vs E xs h))
