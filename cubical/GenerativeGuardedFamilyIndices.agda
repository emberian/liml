{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyIndices where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Sigma.Base using (_×_)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning

module In (sig : Source.Signature) where
  module L = Source.Language sig
  open L using (Sort; Index; Var; Family)

  Sub : List Sort → List Sort → Type
  Sub Ω Ξ = ∀ {a} → Var Ω a → Index Ξ a

  apply : ∀ {Ω Ξ a} → Sub Ω Ξ → Index Ω a → Index Ξ a
  apply σ (L.bound i) = σ i
  apply σ (L.constant k) = L.constant k

  up : ∀ {Ω a b} → Index Ω a → Index (b ∷ Ω) a
  up (L.bound v) = L.bound (L.there v)
  up (L.constant k) = L.constant k

  lift-sub : ∀ {Ω Ξ a} → Sub Ω Ξ → Sub (a ∷ Ω) (a ∷ Ξ)
  lift-sub σ L.here = L.bound L.here
  lift-sub σ (L.there v) = up (σ v)

  instantiate : ∀ {ℓ Ω Ξ} {P : Type ℓ} → Sub Ω Ξ → Family P Ω → Family P Ξ
  instantiate σ L.one = L.one
  instantiate σ (L.same x y) = L.same (apply σ x) (apply σ y)
  instantiate σ (L.both a b) = L.both (instantiate σ a) (instantiate σ b)
  instantiate σ (L.ask m p a) = L.ask m p (instantiate (lift-sub σ) a)
  instantiate σ (L.each m p a) = L.each m p (instantiate (lift-sub σ) a)

  single : ∀ {Ω a} → Index Ω a → Sub (a ∷ Ω) Ω
  single x L.here = x
  single x (L.there i) = L.bound i

  at-index : ∀ {ℓ Ω a} {P : Type ℓ} → Index Ω a → Family P (a ∷ Ω) → Family P Ω
  at-index x = instantiate (single x)

  module Laws {ℓ} (K P : Type ℓ) (table : Meaning.Over.Registry sig K P) where
    module VM = Meaning.Over.At sig K P table
    open VM using (Values; lookup; index; Holds)

    matches : ∀ {Ω Ξ} → Sub Ω Ξ → Values Ξ → Values Ω → Type ℓ
    matches {Ω} σ δ γ = ∀ {a} (v : Var Ω a) → index (σ v) δ ≡ lookup v γ

    index-at : ∀ {Ω Ξ a} (σ : Sub Ω Ξ) {δ : Values Ξ} {γ : Values Ω} → matches σ δ γ →
      (x : Index Ω a) → index (apply σ x) δ ≡ index x γ
    index-at σ e (L.bound v) = e v
    index-at σ e (L.constant _) = refl

    up-at : ∀ {Ω a b} (x : Index Ω a) (δ : Values Ω) (v : Meaning.Over.Registry.Carrier table b) →
      index (up x) (v , δ) ≡ index x δ
    up-at (L.bound _) _ _ = refl
    up-at (L.constant _) _ _ = refl

    under : ∀ {Ω Ξ a} (σ : Sub Ω Ξ) {δ : Values Ξ} {γ : Values Ω} → matches σ δ γ →
      (x : Meaning.Over.Registry.Carrier table a) → matches (lift-sub σ) (x , δ) (x , γ)
    under σ e x L.here = refl
    under σ {δ} e x (L.there v) = up-at (σ v) δ x ∙ e v

    substitute : ∀ {Ω Ξ} (σ : Sub Ω Ξ) (a : Family P Ω) (c : K) (δ : Values Ξ) (γ : Values Ω) →
      matches σ δ γ → Holds (instantiate σ a) c δ ≡ Holds a c γ
    substitute σ L.one c δ γ e = refl
    substitute σ (L.same x y) c δ γ e i = index-at σ e x i ≡ index-at σ e y i
    substitute σ (L.both a b) c δ γ e i = substitute σ a c δ γ e i × substitute σ b c δ γ e i
    substitute σ (L.ask m p a) c δ γ e i = Σ[ q ∈ Permit c m p ]
      substitute (lift-sub σ) a c (read c m p q , δ) (read c m p q , γ) (under σ e (read c m p q)) i
      where open Meaning.Over.Registry table
    substitute σ (L.each m p a) c δ γ e i = (q : Permit c m p) →
      substitute (lift-sub σ) a c (read c m p q , δ) (read c m p q , γ) (under σ e (read c m p q)) i
      where open Meaning.Over.Registry table

    specialize : ∀ {Ω a} (x : Index Ω a) (B : Family P (a ∷ Ω)) (c : K) (δ : Values Ω) →
      Holds (at-index x B) c δ ≡ Holds B c (index x δ , δ)
    specialize x B c δ = substitute (single x) B c δ (index x δ , δ) fitted
      where
      fitted : matches (single x) δ (index x δ , δ)
      fitted L.here = refl
      fitted (L.there _) = refl
