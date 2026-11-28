{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyRules where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; _∷_)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning
import GenerativeGuardedFamilyIndices as Indices

module Proofs {ℓ} (sig : Source.Signature) (P : Type ℓ) where
  module F = Source.Language sig
  module I = Indices.In sig
  open F using (Family; Sort; Index)

  -- Code for a warrant-consuming continuation. Each read binder has its
  -- own sorted output. Rewriting substitutes through the annotations of
  -- every subsequent read, without replaying a method or casting grants.
  data Rule {Ω} : Family P Ω → Family P Ω → Type ℓ where
    identity : ∀ {A} → Rule A A
    then-r : ∀ {A B C} → Rule A B → Rule B C → Rule A C
    pair-r : ∀ {A B C} → Rule A B → Rule A C → Rule A (F.both B C)
    left : ∀ {A B} → Rule (F.both A B) A
    right : ∀ {A B} → Rule (F.both A B) B
    reflexive : ∀ {a} (x : Index Ω a) → Rule F.one (F.same x x)
    rewrite-r : ∀ {a} (A : Family P (a ∷ Ω)) (x y : Index Ω a) →
      Rule (F.both (F.same x y) (I.at-index x A)) (I.at-index y A)
    offer-r : ∀ {m p A B} → Rule A B → Rule (F.ask m p A) (F.ask m p B)
    handle-r : ∀ {m p A B} → Rule A B → Rule (F.each m p A) (F.each m p B)
    respond : ∀ {m p A B} → Rule (F.both (F.each m p A) (F.ask m p B)) (F.ask m p (F.both A B))

  module Installed (K : Type ℓ) (table : Meaning.Over.Registry sig K P) where
    module M = Meaning.Over.At sig K P table
    module I′ = I.Laws K P table
    open Meaning.Over.Registry table using (read)

    execute : ∀ {Ω A B} → Rule {Ω} A B → (c : K) (ξ : M.Values Ω) → M.Holds A c ξ → M.Holds B c ξ
    execute identity c ξ x = x
    execute (then-r f g) c ξ x = execute g c ξ (execute f c ξ x)
    execute (pair-r f g) c ξ x = execute f c ξ x , execute g c ξ x
    execute left c ξ = fst
    execute right c ξ = snd
    execute (reflexive x) _ _ _ = refl
    execute (rewrite-r A x y) c ξ (p , q) = transport
      (I′.specialize x A c ξ ∙ (λ i → M.Holds A c (p i , ξ)) ∙ sym (I′.specialize y A c ξ)) q
    execute (offer-r {m} {p} f) c ξ (permit , q) = permit , execute f c (read c m p permit , ξ) q
    execute (handle-r {m} {p} f) c ξ k permit = execute f c (read c m p permit , ξ) (k permit)
    execute respond c ξ (f , permit , q) = permit , f permit , q
