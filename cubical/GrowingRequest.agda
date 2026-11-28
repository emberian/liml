{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingRequest where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import FiberGrowth
import SourceEquations
import RequestConversion
import ResidentLanguage

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module R = L.Request

  -- Grow the reply domain of a particular checked demand at g. Its
  -- downstream programs still run against the same protocol signature.
  module Grow {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
              (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G)
              {n b : Level} {Fresh : Type n} {Rim : Type b}
              (left : Rim → F (R.nameOf d g)) (right : Rim → Fresh) where

    Branch = Σ X (P.Program A)
    module Gluing = FiberGrowth.Growth left right (λ _ → Branch)

    saved : Gluing.Saved
    saved v = R.destination d (g , v) , L.continuation d g v

    record Obligations : Type (ℓ-max ℓ (ℓ-max n b)) where
      field
        next-cut : Fresh → X
        next-program : (v : Fresh) → P.Program A (next-cut v)
        clock-seam : (s : Rim) → fst (saved (left s)) ≡ next-cut (right s)
        clause-seam : (s : Rim) → PathP (λ i → P.Program A (clock-seam s i))
                         (snd (saved (left s))) (next-program (right s))
    open Obligations

    glue : Obligations → Gluing.Residual saved
    glue o = (λ v → next-cut o v , next-program o v) ,
             (λ s i → clock-seam o s i , clause-seam o s i)

    expose : Gluing.Residual saved → Obligations
    next-cut (expose (branch , seam)) v = fst (branch v)
    next-program (expose (branch , seam)) v = snd (branch v)
    clock-seam (expose (branch , seam)) s i = fst (seam s i)
    clause-seam (expose (branch , seam)) s i = snd (seam s i)

    -- Classify extensions together with the proof that they restrict to
    -- the saved branch. A boundary agreement has both a clock and a clause.
    exact : fiber Gluing.restrict saved ≃ Obligations
    exact = Gluing.growth-obligations saved ∙ₑ isoToEquiv (iso expose glue (λ _ → refl) (λ _ → refl))

    grow-branches : Obligations → Gluing.Section
    grow-branches o = Gluing.extend saved (glue o)

    old-reply : (o : Obligations) (v : F (R.nameOf d g)) → grow-branches o (inl v) ≡ saved v
    old-reply o v = refl

    new-reply : (o : Obligations) (v : Fresh) → grow-branches o (inr v) ≡ (next-cut o v , next-program o v)
    new-reply o v = refl

    exact-seam : (o : Obligations) (s : Rim) →
                 Path (saved (left s) ≡ (next-cut o (right s) , next-program o (right s)))
                      (λ i → grow-branches o (push s i)) (λ i → clock-seam o s i , clause-seam o s i)
    exact-seam o s = refl

  module AfterMove {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
                   (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                   (ky : Tm G (λ _ → X) y) {p : (g : G) → R.nameOf d g ≡ y g}
                   (b : Tm G (λ g → R.nameOf d g ≡ y g) p) (g : G)
                   {n r : Level} {Fresh : Type n} {Rim : Type r}
                   (left : Rim → F (y g)) (right : Rim → Fresh) where
    module K = RequestConversion.At.Key X F gate d ky b
    module End = Grow K.changed g left right

    -- At an old case of the grown fiber, continuation replay starts with
    -- the *corresponding* old reply. The path retains its route component.
    replay-old : (o : End.Obligations) (v : F (y g)) →
                 Path End.Branch (R.destination d (g , K.back g v) , L.continuation d g (K.back g v))
                                 (End.grow-branches o (inl v))
    replay-old o v i = K.Reply.clock g v i , K.Reply.callback g v i

    cross-seam : (o : End.Obligations) (s : Rim) →
                 Path End.Branch (R.destination d (g , K.back g (left s)) , L.continuation d g (K.back g (left s)))
                                 (End.grow-branches o (inr (right s)))
    cross-seam o s = replay-old o (left s) ∙ cong (End.grow-branches o) (push s)
