{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning

data Member {ℓ} {A : Type ℓ} (x : A) : List A → Type ℓ where
  first : ∀ {y xs} → x ≡ y → Member x (y ∷ xs)
  later : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

record Cover {ℓ} (A : Type ℓ) : Type ℓ where
  constructor cover
  field
    entries : List A
    locate : (x : A) → Member x entries

module Search {ℓ} {A : Type ℓ} (P : A → Type ℓ) (inspect : (x : A) → Dec (P x)) where
  Somewhere : List A → Type ℓ
  Somewhere xs = Σ[ x ∈ A ] Member x xs × P x
  Everywhere : List A → Type ℓ
  Everywhere xs = (x : A) → Member x xs → P x

  some : (xs : List A) → Dec (Somewhere xs)
  some [] = no (λ { (_ , () , _) })
  some (x ∷ xs) with inspect x
  ... | yes p = yes (x , first refl , p)
  ... | no absent with some xs
  ...   | yes (y , e , q) = yes (y , later e , q)
  ...   | no rest = no (λ { (y , first e , q) → absent (subst P e q)
                           ; (y , later e , q) → rest (y , e , q) })

  every : (xs : List A) → Dec (Everywhere xs)
  every [] = yes (λ _ ())
  every (x ∷ xs) with inspect x
  ... | no absent = no (λ f → absent (f x (first refl)))
  ... | yes p with every xs
  ...   | no missing = no (λ f → missing (λ y pos → f y (later pos)))
  ...   | yes rest = yes (λ { y (first e) → subst P (sym e) p ; y (later e) → rest y e })

  witness : Cover A → Dec (Σ A P)
  witness (cover entries find) with some entries
  ... | yes (x , _ , p) = yes (x , p)
  ... | no absent = no (λ { (x , p) → absent (x , find x , p) })

  handle : Cover A → Dec ((x : A) → P x)
  handle (cover entries find) with every entries
  ... | yes f = yes (λ x → f x (find x))
  ... | no missing = no (λ f → missing (λ x _ → f x))

module Authorized {ℓ} (sig : Source.Signature) (K P : Type ℓ) (table : Meaning.Over.Registry sig K P) where
  module S = Source.Language sig
  module M = Meaning.Over.At sig K P table
  open Meaning.Over.Registry table

  -- The caller presents a complete roster for each live permission.
  -- This is extra structure on a provider; a higher authorization
  -- interface need not have a discrete finite presentation at all.
  module At (discrete : (a : S.Sort) → Discrete (Carrier a))
    (roster : (c : K) (m : S.Method) (p : P) → Cover (Permit c m p)) where
    decide : ∀ {Ω} (f : S.Family P Ω) (c : K) (ξ : M.Values Ω) → Dec (M.Holds f c ξ)
    decide S.one _ _ = yes tt*
    decide (S.same {a} x y) c ξ = discrete a (M.index x ξ) (M.index y ξ)
    decide (S.both a b) c ξ with decide a c ξ
    ... | no bad = no (λ v → bad (fst v))
    ... | yes left with decide b c ξ
    ...   | no bad = no (λ v → bad (snd v))
    ...   | yes right = yes (left , right)
    decide (S.ask m p b) c ξ = Search.witness under step (roster c m p)
      where
      under = λ g → M.Holds b c (read c m p g , ξ)
      step = λ g → decide b c (read c m p g , ξ)
    decide (S.each m p b) c ξ = Search.handle under step (roster c m p)
      where
      under = λ g → M.Holds b c (read c m p g , ξ)
      step = λ g → decide b c (read c m p g , ξ)

    check-scope : ∀ {Ω} (s : S.Scope P Ω) (c : K) (ξ : M.Values Ω) → Dec (M.Due s c ξ)
    check-scope S.root _ _ = yes tt*
    check-scope (S.inspected s m p) c (x , ξ) with check-scope s c ξ
    ... | no missing = no (λ z → missing (fst z))
    ... | yes parent with Search.witness (λ g → read c m p g ≡ x)
      (λ g → discrete (S.result m) (read c m p g) x) (roster c m p)
    ...   | no bad = no (λ z → bad (snd z))
    ...   | yes read-back = yes (parent , read-back)
    check-scope (S.assumed s a) c ξ with check-scope s c ξ
    ... | no missing = no (λ z → missing (fst z))
    ... | yes parent with decide a c ξ
    ...   | no missing = no (λ z → missing (snd z))
    ...   | yes proof = yes (parent , proof)
