{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamily where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.List.Base using (List; []; _∷_)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Fit
import GenerativeObservationSource as O

-- A signature supplies names, output sorts and literal constants. A
-- written family cannot install a host predicate, invoke an arbitrary
-- function on worlds, or choose the result of running an observation.
record Signature : Type₁ where
  field
    Sort Method : Type
    result : Method → Sort
    Constant : Sort → Type

module Language (sig : Signature) where
  open Signature sig public

  data Var : List Sort → Sort → Type where
    here : ∀ {a Ω} → Var (a ∷ Ω) a
    there : ∀ {a b Ω} → Var Ω a → Var (b ∷ Ω) a

  data Index (Ω : List Sort) (a : Sort) : Type where
    bound : Var Ω a → Index Ω a
    constant : Constant a → Index Ω a

  -- P is the syntax of the paid operand at the base telescope. It may
  -- be an authored typed request, a raw or normal wire subject, or a
  -- realized dependent pair carrying the very proof its term earned.
  data Family {ℓ} (P : Type ℓ) (Ω : List Sort) : Type ℓ where
    one : Family P Ω
    same : ∀ {a} → Index Ω a → Index Ω a → Family P Ω
    both : Family P Ω → Family P Ω → Family P Ω
    ask each : (m : Method) → P → Family P (result m ∷ Ω) → Family P Ω

  -- Previously observed values are named by de Bruijn indices in
  -- subsequent declarations. Each assumption stores its actual proof.
  data Scope {ℓ} (P : Type ℓ) : List Sort → Type ℓ where
    root : Scope P []
    inspected : ∀ {Ω} → Scope P Ω → (m : Method) → P → Scope P (result m ∷ Ω)
    assumed : ∀ {Ω} → Scope P Ω → Family P Ω → Scope P Ω

  map-family : ∀ {ℓ ℓ′ Ω} {P : Type ℓ} {Q : Type ℓ′} → (P → Q) → Family P Ω → Family Q Ω
  map-family f one = one
  map-family f (same a b) = same a b
  map-family f (both a b) = both (map-family f a) (map-family f b)
  map-family f (ask m p b) = ask m (f p) (map-family f b)
  map-family f (each m p b) = each m (f p) (map-family f b)

  map-scope : ∀ {ℓ ℓ′ Ω} {P : Type ℓ} {Q : Type ℓ′} → (P → Q) → Scope P Ω → Scope Q Ω
  map-scope f root = root
  map-scope f (inspected s m p) = inspected (map-scope f s) m (f p)
  map-scope f (assumed s a) = assumed (map-scope f s) (map-family f a)

  -- A single old/new path per subject suffices, even under freshly
  -- observed indices. The result preserves identities at every sort.
  module Action {ℓ ι κ} {P : Type ℓ} {Q : Type ι} {R : Type κ}
    (f : P → Q) (g : Q → R) (h : P → R) (line : (p : P) → g (f p) ≡ h p) where
    family : ∀ {Ω} (a : Family P Ω) → map-family g (map-family f a) ≡ map-family h a
    family one = refl
    family (same x y) = refl
    family (both a b) i = both (family a i) (family b i)
    family (ask m p b) i = ask m (line p i) (family b i)
    family (each m p b) i = each m (line p i) (family b i)

    scope : ∀ {Ω} (s : Scope P Ω) → map-scope g (map-scope f s) ≡ map-scope h s
    scope root = refl
    scope (inspected s m p) i = inspected (scope s i) m (line p i)
    scope (assumed s a) i = assumed (scope s i) (family a i)

  Authored : ∀ {Γ} → G.Tel Γ → List Sort → Type
  Authored s Ω = Family (O.Operand s) Ω
  Telescope : ∀ {Γ} → G.Tel Γ → List Sort → Type
  Telescope s Ω = Scope (O.Operand s) Ω

  module Change {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Fit.SubFit s t σ) where
    operand = O.Substitution.operand {s = s} {u = t} σ fit
    reindex : ∀ {Ω} → Authored s Ω → Authored t Ω
    reindex = map-family operand
    telescope : ∀ {Ω} → Telescope s Ω → Telescope t Ω
    telescope = map-scope operand
