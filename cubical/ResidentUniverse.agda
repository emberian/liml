{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentUniverse where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentLanguage

-- A predicative, inductive-recursive code universe over a ground signature.
-- Codes are one level above their decoded types. Families of codes can
-- depend on the actual inhabitant of the domain's decoding.
module Tarski {ℓ : Level} (Atom : Type ℓ) (Meaning : Atom → Type ℓ) where
  mutual
    data Code : Type (ℓ-suc ℓ) where
      ground : Atom → Code
      Πᶜ Σᶜ : (a : Code) → (decode a → Code) → Code
      Idᶜ : (a : Code) → decode a → decode a → Code

    decode : Code → Type ℓ
    decode (ground n) = Meaning n
    decode (Πᶜ a b) = (v : decode a) → decode (b v)
    decode (Σᶜ a b) = Σ[ v ∈ decode a ] decode (b v)
    decode (Idᶜ a x y) = x ≡ y

  -- These equations extend to varying code families under all substitutions.
  module Contextual {g d} {G : Type g} {D : Type d} (σ : D → G) where
    pull : (G → Code) → D → Code
    pull a d = a (σ d)

    pull-Π : (a : G → Code) (b : (g : G) → decode (a g) → Code) (d : D) →
      decode (pull (λ g → Πᶜ (a g) (b g)) d) ≡ ((v : decode (pull a d)) → decode (b (σ d) v))
    pull-Π a b d = refl

    pull-Σ : (a : G → Code) (b : (g : G) → decode (a g) → Code) (d : D) →
      decode (pull (λ g → Σᶜ (a g) (b g)) d) ≡ (Σ[ v ∈ decode (pull a d) ] decode (b (σ d) v))
    pull-Σ a b d = refl

    pull-Id : (a : G → Code) (x y : (g : G) → decode (a g)) (d : D) →
      decode (pull (λ g → Idᶜ (a g) (x g) (y g)) d) ≡ (x (σ d) ≡ y (σ d))
    pull-Id a x y d = refl

  -- Identity elimination for all code-valued motives, including nested Idᶜ.
  Jᶜ : (a : Code) (x : decode a) (m : (y : decode a) → decode (Idᶜ a x y) → Code) →
       decode (m x refl) → (y : decode a) (p : decode (Idᶜ a x y)) → decode (m y p)
  Jᶜ a x m z y p = J (λ y p → decode (m y p)) z p

  Jᶜ-refl : (a : Code) (x : decode a) (m : (y : decode a) → decode (Idᶜ a x y) → Code) →
       (z : decode (m x refl)) → Jᶜ a x m z x refl ≡ z
  Jᶜ-refl a x m z = JRefl (λ y p → decode (m y p)) z

-- A next universe can classify the preceding *whole space of codes*. The
-- earlier universe embeds as decoded types with an explicit universe lift.
module Hierarchy {ℓ : Level} (Atom : Type ℓ) (Meaning : Atom → Type ℓ) where
  module U₀ = Tarski Atom Meaning

  data UpperAtom : Type (ℓ-suc ℓ) where
    small : U₀.Code → UpperAtom
    universe : UpperAtom

  decodeAtom : UpperAtom → Type (ℓ-suc ℓ)
  decodeAtom (small a) = Lift {j = ℓ-suc ℓ} (U₀.decode a)
  decodeAtom universe = U₀.Code

  module U₁ = Tarski UpperAtom decodeAtom

  codes : U₁.Code
  codes = U₁.ground universe

  up : U₀.Code → U₁.Code
  up a = U₁.ground (small a)

  -- This type in U₁ binds a code in U₀ and returns a value of that code.
  code-data : U₁.Code
  code-data = U₁.Σᶜ codes up

  code-function : U₁.Code
  code-function = U₁.Πᶜ codes up

  decode-code-data : U₁.decode code-data ≡ (Σ[ a ∈ U₀.Code ] Lift {j = ℓ-suc ℓ} (U₀.decode a))
  decode-code-data = refl

  module M = ResidentLanguage.Machine UpperAtom decodeAtom (λ x q → x)

  -- Γ = (cut, authority : F(cut), catalogue, resolve : F(catalogue) → Name).
  -- The source is generic in its catalogue. Installation fixes the catalogue
  -- to U₀ and its resolver to 'small', which types the next data reply.
  Start = Σ (Unit* {ℓ-suc ℓ}) (λ _ → UpperAtom)
  Auth = Σ Start (λ g → decodeAtom (snd g))
  Catalog = Σ Auth (λ _ → UpperAtom)
  Bindings = Σ Catalog (λ c → decodeAtom (snd c) → UpperAtom)

  bindings : M.Con Bindings
  bindings = M.extend (M.extend (M.extend (M.extend M.empty M.name) (M.evidence M.top)) M.name)
                      (M.piT (M.evidence M.top) M.name)

  cut : Bindings → UpperAtom
  cut g = snd (fst (fst (fst g)))

  cutT : M.Tm Bindings (λ _ → UpperAtom) cut
  cutT = M.inst (M.inst (M.inst M.top M.wk) M.wk) M.wk

  warrantT : M.Tm Bindings (λ g → decodeAtom (cut g)) (λ g → snd (fst (fst g)))
  warrantT = M.inst (M.inst M.top M.wk) M.wk

  catalogueT : M.Tm Bindings (λ _ → UpperAtom) (λ g → snd (fst g))
  catalogueT = M.inst M.top M.wk

  FirstReply = Σ Bindings (λ g → decodeAtom (snd (fst g)))

  decodedKey : M.Tm FirstReply (λ _ → UpperAtom) (λ z → snd (fst z) (snd z))
  decodedKey = M.app (M.inst M.top M.wk) M.top

  fetch : M.Body bindings cut decodeAtom
  fetch = M.demand catalogueT warrantT (M.inst cutT M.wk)
    (M.demand decodedKey (M.inst warrantT M.wk) (M.inst decodedKey M.wk) (M.finish M.top))

  image : M.Image bindings decodeAtom
  image = M.archive cut cutT (M.evidence M.top) fetch

  -- The initial read is authorized by an existing lower-universe code.
  -- Which code authorizes the read is independent of the code it retrieves.
  load : U₀.Code → Bindings
  load authority = ((((tt* , universe) , authority) , universe) , small)

  read-type : (authority : U₀.Code) → M.Run fetch (load authority) ≃ U₁.decode code-data
  read-type authority = isoToEquiv
    (iso (λ (c , v , _) → c , v) (λ (c , v) → c , v , tt*)
         (λ _ → refl) (λ { (c , v , tt*) → refl }))

  reached : (authority c : U₀.Code) (v : U₀.decode c) →
    M.stop fetch (load authority) (c , lift v , tt*) ≡ small c
  reached authority c v = refl

  returned : (authority c : U₀.Code) (v : U₀.decode c) →
    lower (M.result fetch (load authority) (c , lift v , tt*)) ≡ v
  returned authority c v = refl
