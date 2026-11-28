{-# OPTIONS --cubical --safe --guardedness #-}
module RequestNormalization where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import ResidentLanguage
import SourceEquations
import PureConversionNormalization
import RequestReadback

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module N = PureConversionNormalization.Normalization X F
  module Read = RequestReadback.At X F gate

  -- Compile the actual flattened conversion derivation to source path
  -- syntax and lift its preservation square through the request binder.
  module WithProgram {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
                   (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                   (ky : Tm G (λ _ → X) y) (e : Read.W.Derivation (L.Request.key d) ky) where
    open Read.Along d ky e (N.flatten (Read.W.rule e)) (N.path-preservation (Read.W.rule e)) public

  module Converted {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
                   (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                   (ky : Tm G (λ _ → X) y) (e : Conv G (L.Request.key d) ky) where
    open WithProgram d ky (Read.W.proved e (Read.W.reflect e)) public
