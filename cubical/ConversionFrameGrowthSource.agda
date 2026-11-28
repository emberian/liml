{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameGrowthSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.HITs.Pushout.Base using (Pushout; inl)
open import ConversionFrameGrowth using (module Resident)
import ConversionFrame

import ResidentLanguage
import RequestConversion
import SourceEquations
import GrowingRequest

-- A checked source conversion supplies its own route and callback paths.
-- Read the previous receipt by pulling it back along that callback, then
-- carry its proof forward along this very key, warrant, reply and play.
module Source {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate using (Con; Tm; signature)
  module L = SourceEquations.Laws X F gate using (Request; module Request; continuation)
  module R = L.Request using (nameOf; warrant; destination)
  module Moved {G : Type ℓ} {Γ : Con G} {home : G → X} {A : X → Type ℓ}
               (d : L.Request {Γ = Γ} {x = home} {A = A}) {dest : G → X}
               (key : Tm G (λ _ → X) dest) {p : (g : G) → R.nameOf d g ≡ dest g}
               (bridge : Tm G (λ g → R.nameOf d g ≡ dest g) p) (g : G) where
    module K = RequestConversion.At.Key X F gate d key bridge using (changed; warrant-line; back; module Reply)
    module Run = Resident signature A using (Branch; Play)

    Warrant : X → Type ℓ
    Warrant k = F (gate (home g) k)
    module Trips = ConversionFrame.Paths Warrant using (Point; Trip)
    here : Trips.Trip (R.nameOf d g , R.warrant d g) (dest g , R.warrant K.changed g)
    here = p g , K.warrant-line g

    old : F (R.nameOf d g) → Run.Branch
    old v = R.destination d (g , v) , L.continuation d g v
    next : F (dest g) → Run.Branch
    next v = R.destination K.changed (g , v) , L.continuation K.changed g v

    callback : (v : F (dest g)) → old (K.back g v) ≡ next v
    callback v i = K.Reply.clock g v i , K.Reply.callback g v i

    received : (v : F (dest g)) (ρ : Run.Play (next v)) →
      PathP (λ i → Run.Play (callback v i)) (subst Run.Play (sym (callback v)) ρ) ρ
    received v ρ i = subst-filler Run.Play (sym (callback v)) ρ (~ i)

    module Archive {h : Level}
                   (H : (kw : Trips.Point) (v : F (fst kw)) (b : Run.Branch) → Run.Play b → Type h)
                   (saved : (v : F (R.nameOf d g)) (ρ : Run.Play (old v)) →
                            H (R.nameOf d g , R.warrant d g) v (old v) ρ) where
      claim-path : (v : F (dest g)) (ρ : Run.Play (next v)) →
                   H (R.nameOf d g , R.warrant d g) (K.back g v) (old (K.back g v)) (received v ρ i0)
                   ≡ H (dest g , R.warrant K.changed g) v (next v) ρ
      claim-path v ρ i =
        H (here .fst i , here .snd i) (K.Reply.received g v i) (callback v i) (received v ρ i)

      moved : (v : F (dest g)) (ρ : Run.Play (next v)) →
              H (dest g , R.warrant K.changed g) v (next v) ρ
      moved v ρ = transport (claim-path v ρ) (saved (K.back g v) (received v ρ i0))

      moved-line : (v : F (dest g)) (ρ : Run.Play (next v)) →
        PathP (λ i → claim-path v ρ i) (saved (K.back g v) (received v ρ i0)) (moved v ρ)
      moved-line v ρ = transport-filler (claim-path v ρ) (saved (K.back g v) (received v ρ i0))

      module Grow {n b e : Level} {New : Type n} {Rim : Type b}
                  (left : Rim → F (dest g)) (right : Rim → New)
                  (Q : (z : Pushout left right) (br : Run.Branch) → Run.Play br → Type e)
                  (renew : (v : F (dest g)) (ρ : Run.Play (next v)) →
                           H (dest g , R.warrant K.changed g) v (next v) ρ → Q (inl v) (next v) ρ) where
        module B = GrowingRequest.At.Grow X F gate K.changed g left right using (Obligations; glue; expose)
        module C = Resident.Chart signature A left right Q using (module J; module On)
        kept : C.J.Whole.Saved
        kept v = next v , (λ ρ → renew v ρ (moved v ρ))
        module T = C.On kept using (reconstruct; module Chosen)

        -- The raw component here is the source calculus's actual repair
        -- record (next cut, clause, clock path and dependent clause path).
        source-edits : fiber C.J.Whole.restrict kept ≃
                       (Σ[ edit ∈ B.Obligations ] T.Chosen.Evidence (B.glue edit))
        source-edits = T.reconstruct ∙ₑ
          Σ-cong-equiv-fst {B = λ edit → T.Chosen.Evidence (B.glue edit)}
            (isoToEquiv (iso B.expose B.glue (λ _ → refl) (λ _ → refl)))
