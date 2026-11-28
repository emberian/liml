{-# OPTIONS --cubical --safe --guardedness #-}
module QuotedResident where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false; _or_)
import QuotedPure
import ResidentLanguage

module Reflection {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  module R = QuotedPure.Reification X F
  module L = R.L

  private
    variable
      G : Type ℓ
      x : G → X
      A : X → Type ℓ

  -- Each term field is a deep pure constructor tree. The key indexes the
  -- reply binder by its meaning. The code under that binder can refer to
  -- the actual reply both in its next cut and in later requests.
  data Code {G : Type ℓ} (x : G → X) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    retᶜ : {t : (g : G) → A (x g)} →
      R.Code (L.tmS G (λ g → A (x g)) t) → Code x A
    branchᶜ : {v : G → M.Flag} →
      R.Code (L.tmS G (λ _ → M.Flag) v) → (Bool → Code x A) → Code x A
    requestᶜ : {q : G → X} {u : (g : G) → F (gate (x g) (q g))}
      {y : Σ G (λ g → F (q g)) → X} →
      R.Code (L.tmS G (λ _ → X) q) →
      R.Code (L.tmS G (λ g → F (gate (x g) (q g))) u) →
      R.Code (L.tmS (Σ G (λ g → F (q g))) (λ _ → X) y) →
      Code y A → Code x A

  quoteBody : {Γ : M.Con G} → M.Body Γ x A → Code x A
  quoteBody (M.finish t) = retᶜ (R.encode (L.tmS _ _ _) t)
  quoteBody (M.choose flag arms) =
    branchᶜ (R.encode (L.tmS _ _ _) flag) (λ v → quoteBody (arms v))
  quoteBody (M.demand k w r b) =
    requestᶜ (R.encode (L.tmS _ _ _) k) (R.encode (L.tmS _ _ _) w)
      (R.encode (L.tmS _ _ _) r) (quoteBody b)

  readBody : (Γ : M.Con G) → Code x A → M.Body Γ x A
  readBody Γ (retᶜ t) = M.finish (R.decode (L.tmS _ _ _) t)
  readBody Γ (branchᶜ flag arms) =
    M.choose (R.decode (L.tmS _ _ _) flag) (λ v → readBody Γ (arms v))
  readBody Γ (requestᶜ k w r b) =
    let key = R.decode (L.tmS _ _ _) k in
    M.demand key (R.decode (L.tmS _ _ _) w) (R.decode (L.tmS _ _ _) r)
      (readBody (M.extend Γ (M.evidence key)) b)

  -- Quantifying over a path of contexts lets the inductive hypothesis
  -- follow the particular decoded key under demand. No equality of proofs
  -- or truncation of the scope path is needed.
  roundAt : {Γ Δ : M.Con G} (p : Δ ≡ Γ) (b : M.Body Γ x A) →
    PathP (λ i → M.Body (p i) x A) (readBody Δ (quoteBody b)) b
  roundAt p (M.finish t) i = M.finish (R.decode-encode (L.tmS _ _ _) t i)
  roundAt p (M.choose flag arms) i =
    M.choose (R.decode-encode (L.tmS _ _ _) flag i) (λ v → roundAt p (arms v) i)
  roundAt p (M.demand k w r b) i =
    let kp = R.decode-encode (L.tmS _ _ _) k in
    M.demand (kp i) (R.decode-encode (L.tmS _ _ _) w i)
      (R.decode-encode (L.tmS _ _ _) r i)
      (roundAt (λ j → M.extend (p j) (M.evidence (kp j))) b i)

  body-roundtrip : {Γ : M.Con G} (b : M.Body Γ x A) →
    readBody Γ (quoteBody b) ≡ b
  body-roundtrip = roundAt refl

  code-roundtrip : (Γ : M.Con G) (c : Code x A) → quoteBody (readBody Γ c) ≡ c
  code-roundtrip Γ (retᶜ t) i = retᶜ (R.encode-decode (L.tmS _ _ _) t i)
  code-roundtrip Γ (branchᶜ f b) i =
    branchᶜ (R.encode-decode (L.tmS _ _ _) f i) (λ v → code-roundtrip Γ (b v) i)
  code-roundtrip Γ (requestᶜ k w r b) i =
    requestᶜ (R.encode-decode (L.tmS _ _ _) k i)
      (R.encode-decode (L.tmS _ _ _) w i) (R.encode-decode (L.tmS _ _ _) r i)
      (code-roundtrip (M.extend Γ (M.evidence (R.decode (L.tmS _ _ _) k))) b i)

  body≃code : (Γ : M.Con G) → M.Body Γ x A ≃ Code x A
  body≃code Γ = isoToEquiv (iso quoteBody (readBody Γ) (code-roundtrip Γ) body-roundtrip)

  -- A structural query traverses the dormant arm too. Executing a body
  -- would reveal only the arm selected by its flag in the current history.
  containsDemand : Code x A → Bool
  containsDemand (retᶜ _) = false
  containsDemand (branchᶜ _ arms) = containsDemand (arms true) or containsDemand (arms false)
  containsDemand (requestᶜ _ _ _ _) = true

  record ImageCode (G : Type ℓ) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    constructor archivedᶜ
    field
      scope : R.Code (L.conS G)
      cut : G → X
      atCut : R.Code (L.tmS G (λ _ → X) cut)
      resultTy : R.Code (L.tyS M.One (λ z → A (snd z)))
      script : Code cut A
  open ImageCode

  quoteImage : {Γ : M.Con G} → M.Image Γ A → ImageCode G A
  quoteImage {Γ = Γ} (M.archive x t a b) =
    archivedᶜ (R.encode (L.conS _) Γ) x (R.encode (L.tmS _ _ _) t)
      (R.encode (L.tyS _ _) a) (quoteBody b)

  readImage : (c : ImageCode G A) → M.Image (R.decode (L.conS G) (scope c)) A
  readImage (archivedᶜ Γ x t a b) =
    M.archive x (R.decode (L.tmS _ _ _) t) (R.decode (L.tyS _ _) a)
      (readBody (R.decode (L.conS _) Γ) b)

  image-roundtrip : {Γ : M.Con G} (im : M.Image Γ A) →
    PathP (λ i → M.Image (R.decode-encode (L.conS _) Γ i) A)
      (readImage (quoteImage im)) im
  image-roundtrip {Γ = Γ} (M.archive x t a b) i =
    M.archive x (R.decode-encode (L.tmS _ _ _) t i) (R.decode-encode (L.tyS _ _) a i)
      (roundAt (R.decode-encode (L.conS _) Γ) b i)

  ScopedImage : (G : Type ℓ) (A : X → Type ℓ) → Type (ℓ-suc ℓ)
  ScopedImage G A = Σ[ Γ ∈ M.Con G ] M.Image Γ A

  images≃codes : ScopedImage G A ≃ ImageCode G A
  images≃codes = isoToEquiv (iso (λ p → quoteImage (snd p))
    (λ c → R.decode (L.conS _) (scope c) , readImage c)
    (λ { (archivedᶜ Γ x t a b) i →
      archivedᶜ (R.encode-decode (L.conS _) Γ i) x
        (R.encode-decode (L.tmS _ _ _) t i) (R.encode-decode (L.tyS _ _) a i)
        (code-roundtrip (R.decode (L.conS _) Γ) b i) })
    (λ { (Γ , im) i → R.decode-encode (L.conS _) Γ i , image-roundtrip im i }))
