{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyMeaning where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeGuardedFamily as Source

module Over {ℓ} (sig : Source.Signature) (Cut Subject : Type ℓ) where
  module L = Source.Language sig
  open L using (Sort; Method; result; Constant; Scope; Family)

  -- Different vats may implement a method at different output types
  -- and cuts. Its full paid subject is part of the permission and read.
  record Registry : Type (ℓ-suc ℓ) where
    field
      Carrier : Sort → Type ℓ
      literal : ∀ {a} → Constant a → Carrier a
      Permit : Cut → Method → Subject → Type ℓ
      read : (c : Cut) (m : Method) (p : Subject) → Permit c m p → Carrier (result m)

  module At (table : Registry) where
    open Registry table

    Values : List Sort → Type ℓ
    Values [] = Unit*
    Values (a ∷ Ω) = Carrier a × Values Ω

    lookup : ∀ {Ω a} → L.Var Ω a → Values Ω → Carrier a
    lookup L.here (x , _) = x
    lookup (L.there v) (_ , ξ) = lookup v ξ

    index : ∀ {Ω a} → L.Index Ω a → Values Ω → Carrier a
    index (L.bound v) ξ = lookup v ξ
    index (L.constant k) _ = literal k

    Holds : ∀ {Ω} → Family Subject Ω → Cut → Values Ω → Type ℓ
    Holds L.one c ξ = Unit*
    Holds (L.same x y) c ξ = index x ξ ≡ index y ξ
    Holds (L.both a b) c ξ = Holds a c ξ × Holds b c ξ
    Holds (L.ask m p f) c ξ = Σ[ q ∈ Permit c m p ] Holds f c (read c m p q , ξ)
    Holds (L.each m p f) c ξ = (q : Permit c m p) → Holds f c (read c m p q , ξ)

    -- At a proposed output w the extension holds the live permission
    -- and the path from its actual observed result to w. Higher paths
    -- of the result and multiple distinct reads remain observable.
    Due : ∀ {Ω} → Scope Subject Ω → Cut → Values Ω → Type ℓ
    Due L.root c ξ = Unit*
    Due (L.inspected s m p) c (v , ξ) = Due s c ξ × (Σ[ q ∈ Permit c m p ] read c m p q ≡ v)
    Due (L.assumed s f) c ξ = Due s c ξ × Holds f c ξ

    World : ∀ {Ω} → Scope Subject Ω → Cut → Type ℓ
    World {Ω} s c = Σ (Values Ω) (Due s c)

    module Observe {Ω} (s : Scope Subject Ω) (c : Cut) (m : Method) (p : Subject) where
      extended = L.inspected s m p
      Child = World extended c

      record-read : World s c → Permit c m p → Child
      record-read (ξ , h) q = (read c m p q , ξ) , h , q , refl

      forget : Child → World s c × Permit c m p
      forget ((v , ξ) , h , q , track) = (ξ , h) , q

      recorded : (w : Child) → record-read (fst (forget w)) (snd (forget w)) ≡ w
      recorded ((v , ξ) , h , q , track) i = (track i , ξ) , h , q , (λ j → track (i ∧ j))

      -- For each old world, constructing a new world asks for exactly a
      -- permission to inspect this subject. No choice of arbitrary output
      -- or proof irrelevance is required.
      extension : Child ≃ (World s c × Permit c m p)
      extension = isoToEquiv (iso forget (λ { (w , q) → record-read w q }) (λ _ → refl) recorded)

      -- The conclusion may depend on the entire resulting world, even
      -- on the path by which the reported value was identified.
      eliminate : ∀ {l} (B : Child → Type l) →
        ((w : World s c) (q : Permit c m p) → B (record-read w q)) → (z : Child) → B z
      eliminate B body z = subst B (recorded z) (body (fst (forget z)) (snd (forget z)))

      beta : ∀ {l} (B : Child → Type l)
        (body : (w : World s c) (q : Permit c m p) → B (record-read w q))
        (w : World s c) (q : Permit c m p) → eliminate B body (record-read w q) ≡ body w q
      beta B body w q = substRefl {B = B} (body w q)

      run : (f : Family Subject (result m ∷ Ω)) →
        ((w : World s c) → Holds (L.each m p f) c (fst w)) → (z : Child) → Holds f c (fst z)
      run f = eliminate (λ z → Holds f c (fst z))

      park : (f : Family Subject (result m ∷ Ω)) (w : World s c) →
        Holds (L.ask m p f) c (fst w) → World (L.assumed extended f) c
      park f w (q , proof) = fst child , snd child , proof
        where child = record-read w q
