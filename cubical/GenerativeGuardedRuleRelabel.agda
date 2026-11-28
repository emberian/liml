{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedRuleRelabel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua; ua→; ua-gluePath)
open import Cubical.Data.List.Base using (_∷_)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyIndices as Index
import GenerativeGuardedFamilyRules as Rules
import GenerativeGuardedFamilyMeaning as Meaning

module Relabel {ℓ κ} (sig : Source.Signature) {P : Type ℓ} {Q : Type κ} (f : P → Q) where
  module F = Source.Language sig
  module V = Index.In sig
  module From = Rules.Proofs sig P
  module To = Rules.Proofs sig Q

  -- The rewrite rule specializes a whole family under a sorted index.
  -- Relabeling keeps that index, even beneath additional read binders.
  specialize : ∀ {Ω Ξ} (σ : V.Sub Ω Ξ) (A : F.Family P Ω) →
    F.map-family f (V.instantiate σ A) ≡ V.instantiate σ (F.map-family f A)
  specialize σ F.one = refl
  specialize σ (F.same x y) = refl
  specialize σ (F.both a b) i = F.both (specialize σ a i) (specialize σ b i)
  specialize σ (F.ask m p a) i = F.ask m (f p) (specialize (V.lift-sub σ) a i)
  specialize σ (F.each m p a) i = F.each m (f p) (specialize (V.lift-sub σ) a i)

  map-rule : ∀ {Ω A B} → From.Rule {Ω} A B → To.Rule (F.map-family f A) (F.map-family f B)
  map-rule From.identity = To.identity
  map-rule (From.then-r d e) = To.then-r (map-rule d) (map-rule e)
  map-rule (From.pair-r d e) = To.pair-r (map-rule d) (map-rule e)
  map-rule From.left = To.left
  map-rule From.right = To.right
  map-rule (From.reflexive x) = To.reflexive x
  map-rule (From.rewrite-r A x y) = transport
    (λ i → To.Rule (F.both (F.same x y) (specialize (V.single x) A (~ i)))
                   (specialize (V.single y) A (~ i))) (To.rewrite-r (F.map-family f A) x y)
  map-rule (From.offer-r d) = To.offer-r (map-rule d)
  map-rule (From.handle-r d) = To.handle-r (map-rule d)
  map-rule From.respond = To.respond

  rewrite-path : ∀ {Ω a} (A : F.Family P (a ∷ Ω)) (x y : F.Index Ω a) →
    PathP (λ j → To.Rule (F.both (F.same x y) (specialize (V.single x) A j))
                        (specialize (V.single y) A j))
      (map-rule (From.rewrite-r A x y)) (To.rewrite-r (F.map-family f A) x y)
  rewrite-path A x y j = transport-filler
    (λ i → To.Rule (F.both (F.same x y) (specialize (V.single x) A (~ i)))
                   (specialize (V.single y) A (~ i))) (To.rewrite-r (F.map-family f A) x y) (~ j)

module Dictionaries {ℓ} (sig : Source.Signature) (K Q : Type ℓ) where
  module F = Source.Language sig
  module M = Meaning.Over sig K Q

  -- The two dictionaries may even represent every sort and grant at
  -- different types. Named constants and reads have to commute with the
  -- chosen equivalences at the actual subject and permission.
  record Agreement (left right : M.Registry) : Type (ℓ-suc ℓ) where
    module L = M.Registry left
    module R = M.Registry right
    field
      carrier : (a : F.Sort) → L.Carrier a ≃ R.Carrier a
      literal : ∀ {a} (x : F.Constant a) → fst (carrier a) (L.literal x) ≡ R.literal x
      grant : (c : K) (m : F.Method) (p : Q) → L.Permit c m p ≃ R.Permit c m p
      read : (c : K) (m : F.Method) (p : Q) (q : L.Permit c m p) →
        fst (carrier (F.result m)) (L.read c m p q) ≡ R.read c m p (fst (grant c m p) q)

    line : left ≡ right
    M.Registry.Carrier (line i) a = ua (carrier a) i
    M.Registry.literal (line i) {a} x = ua-gluePath (carrier a) (literal x) i
    M.Registry.Permit (line i) c m p = ua (grant c m p) i
    M.Registry.read (line i) c m p = ua→ {e = grant c m p} {B = λ j → ua (carrier (F.result m)) j}
      {f₀ = L.read c m p} {f₁ = R.read c m p}
      (λ q → ua-gluePath (carrier (F.result m)) (read c m p q)) i

module Install {ℓ κ} (sig : Source.Signature) {P : Type ℓ} (K Q : Type κ) where
  module F = Source.Language sig
  module M = Meaning.Over sig K Q
  module R = Rules.Proofs sig P
  module Target = Rules.Proofs sig Q

  run : (f : P → Q) (t : M.Registry) → ∀ {Ω A B} → R.Rule {Ω} A B →
    (c : K) (ξ : M.At.Values t Ω) →
    M.At.Holds t (F.map-family f A) c ξ → M.At.Holds t (F.map-family f B) c ξ
  run f t d = Target.Installed.execute K t (Relabel.map-rule sig f d)

  -- A single compiled continuation runs throughout this path. In the
  -- rewrite case both specialization casts and the argument's higher
  -- equality travel with the interpretation. In respond the same grant
  -- remains shared by the handler and its offered branch throughout.
  module Along {f g : P → Q} (subjects : (p : P) → f p ≡ g p)
    {t u : M.Registry} (providers : t ≡ u) where
    at : I → P → Q
    at i p = subjects p i

    execute : ∀ {Ω A B} (d : R.Rule {Ω} A B) {c c′ : K} (cut : c ≡ c′)
      {ξ : M.At.Values t Ω} {ζ : M.At.Values u Ω} (values : PathP (λ i → M.At.Values (providers i) Ω) ξ ζ)
      {h : M.At.Holds t (F.map-family f A) c ξ} {k : M.At.Holds u (F.map-family g A) c′ ζ} →
      PathP (λ i → M.At.Holds (providers i) (F.map-family (at i) A) (cut i) (values i)) h k →
      PathP (λ i → M.At.Holds (providers i) (F.map-family (at i) B) (cut i) (values i))
        (run f t d c ξ h) (run g u d c′ ζ k)
    execute d cut values old i = run (at i) (providers i) d (cut i) (values i) (old i)
