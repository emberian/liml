{-# OPTIONS --cubical --safe --guardedness #-}
module PureAlgebra where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Properties using (injSuc; snotz)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool.Base using (true)
import PurePresentation
import LayerMaps

module Present {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open PurePresentation.Present X F
  open L
  open Raw hiding (Section)
  module Maps = LayerMaps.Maps X F

  module Initial {m : Level} (R : Sort → Type m) (act : {s : Sort} → Layer R s → R s) where
    open Algebra R act
    Map : Type (ℓ-max (ℓ-suc ℓ) m)
    Map = {s : Sort} → Syntax s → R s

    action : Map → {s : Sort} → Layer Syntax s → R s
    action f u = act (mapLayer {R = Syntax} {T = R} f u)

    NodeMaps = Σ[ f ∈ Map ] Maps.NodeLaws R f (action f)
    AlgebraMaps = Σ[ f ∈ Map ] Maps.LayerLaws R f (action f)

    private
      pack : Hom.Section → NodeMaps
      pack h = (λ {s} → Hom.Section.run h {s}) , (λ {s} → Hom.Section.β h {s})

      unpack : NodeMaps → Hom.Section
      Hom.Section.run (unpack (f , β)) {s} = f {s}
      Hom.Section.β (unpack (f , β)) {s} = β {s}

      orientation : Hom.Section ≃ AlgebraMaps
      orientation = compEquiv (isoToEquiv (iso pack unpack (λ _ → refl) (λ _ → refl)))
        (Σ-cong-equiv-snd {A = Map} {B = λ f → Maps.NodeLaws R f (action f)}
          {B' = λ f → Maps.LayerLaws R f (action f)}
          (λ (f : Map) → Maps.node-laws≃layer-laws R f (action f)))

    -- An algebra map is now exactly a family of maps and a specified path
    -- closing its commuting square for *each layer of constructor data*.
    layer-algebra-initial : isContr AlgebraMaps
    layer-algebra-initial = subst isContr (ua orientation) pure-homotopy-initial

  -- A concrete test of the distinction between this presentation and a
  -- conversion quotient: the unique node count observes an explicit
  -- identity substitution, while pure conversion can remove it.
  module Count where
    Constant : Sort → Type₀
    Constant _ = ℕ

    sum : (ss : List Sort) → Slots Constant ss → ℕ
    sum [] _ = 0
    sum (_ ∷ ss) (n , ns) = n + sum ss ns

    count-step : {s : Sort} → Layer Constant s → ℕ
    count-step (op , xs) = ℕ.suc (sum (children op) xs)

    module C = Algebra Constant count-step

    count : {s : Sort} → Syntax s → ℕ
    count {s} = C.Hom.Section.run (fst C.pure-homotopy-initial) {s}

    module _ (G : Type ℓ) where
      index = tmS G (λ _ → Flag) (λ _ → lift true)

      convertible : Conv G (inst trueT ident) trueT
      convertible = instId trueT

      raw-distinct : (inst trueT ident ≡ (trueT {G = G})) → ⊥
      raw-distinct p = snotz (injSuc (cong (count {index}) p))
