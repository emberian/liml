{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceMonodromy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; isEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.Path using (PathP≃Path)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; not; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import InternalOperationCode using (Chart; origin; turn; Orientation; flips)
open import GenerativeSliceGuardSource using (ambient; cut; visible-mask)
import PureLambdaSyntax as L
import GenerativeEmbedding as Emb
import GenerativeSupportMask as Mask
import GenerativeSupportClosure as Closure
import GenerativeSliceWorlds as Worlds
import GenerativeSliceClocks as Clocks

-- The cut and the four-field source are those of GenerativeSliceGuardSource.
-- The missed ticket's raw value is unique. Its proof carries the orientation
-- of the guard address in the resident chart.
Answers : Chart → Unit → Type
Answers x _ = Orientation x

private
  module E = Emb.Model Chart Unit Answers using (worlds; module I; module D)
  module D = E.D using (Env; extend)
  module Model = Worlds.Model Chart Unit Answers using (module At)
  retained : Closure.Closed cut visible-mask
  retained = ((tt , tt) , (tt , tt)) , Mask.least (Mask.mark {a = L.ticket} (Mask.mark {a = L.key} Mask.nil true) true)

module W = Model.At cut visible-mask retained using
  (Visible; Full; project; Repairs; world-extensions; short; keep)
module History = Clocks.Lifts W.project W.Repairs W.world-extensions using (Rail; paths)

visible : Chart → W.Visible
visible x = (((tt* , origin , tt*) , tt , false) , x , tt*)

private
  kept = Mask.select visible-mask
  old-env : D.Env kept → D.Env ambient
  old-env ξ = D.extend ξ tt

  visible-raw : (ξ : D.Env kept) → Path (D.Env kept) (W.keep (old-env ξ)) ξ
  visible-raw ξ i v = component v i
    where
    component : ∀ {a} (v : L.Var kept a) → W.keep (old-env ξ) v ≡ ξ v
    component L.vz = refl
    component (L.vs L.vz) = refl
    component (L.vs (L.vs L.vz)) = refl

  original-raw : (ρ : D.Env ambient) → Path (D.Env ambient) (old-env (W.keep ρ)) ρ
  original-raw ρ i v = component v i
    where
    component : ∀ {a} (v : L.Var ambient a) → old-env (W.keep ρ) v ≡ ρ v
    component L.vz = refl
    component (L.vs L.vz) = refl
    component (L.vs (L.vs L.vz)) = refl
    component (L.vs (L.vs (L.vs L.vz))) = refl

  keep-iso : Iso (D.Env ambient) (D.Env kept)
  keep-iso = iso W.keep old-env visible-raw original-raw

  keep-equiv : isEquiv {B = D.Env kept} W.keep
  keep-equiv = isoToIsEquiv keep-iso

-- A full cover of the visible guard chart. This equivalence classifies
-- all full worlds over the frame, including their identification of the
-- visible coordinates. Restricting the raw environment to Unit does not
-- make the authorization fiber contractible.
abstract
  witnesses : (x : Chart) → W.Repairs (visible x) ≃ Orientation x
  witnesses x = Σ-contractFst (isEquiv.equiv-proof keep-equiv (E.I.env (E.worlds W.short) (visible x))) ∙ₑ
    isoToEquiv (iso snd (λ b → tt* , b) (λ _ → refl) (λ _ → refl))

Fiber : Chart → Type
Fiber x = fiber W.project (visible x)

reading : (x : Chart) → Fiber x ≃ Orientation x
reading x = W.world-extensions (visible x) ∙ₑ witnesses x

restore : (x : Chart) → Orientation x → Fiber x
restore x = invEq (reading x)

-- A caller can prescribe any chart path. Identifying its endpoints
-- does not discard the history or its action on the hidden receipt.
motion : ∀ {x y} (p : x ≡ y) (f : Fiber x) (g : Fiber y) →
  History.Rail (cong visible p) f g ≃
  PathP (λ i → Orientation (p i)) (fst (reading x) f) (fst (reading y) g)
motion {x} {y} p f g = History.paths (cong visible p) f g ∙ₑ
  Clocks.displayed {P = λ x → W.Repairs (visible x)} {Q = Orientation} witnesses p
    (fst (W.world-extensions (visible x)) f) (fst (W.world-extensions (visible y)) g)

one-turn : (b c : Bool) →
  History.Rail (cong visible turn) (restore origin b) (restore origin c) ≃ (not b ≡ c)
one-turn b c = motion turn (restore origin b) (restore origin c) ∙ₑ
  PathP≃Path (λ i → Orientation (turn i)) (fstTrack i0) (sndTrack i0) ∙ₑ
  pathToEquiv (λ i → flips (fstTrack i0) i ≡ sndTrack i0) ∙ₑ
  pathToEquiv (λ i → not (fstTrack i) ≡ sndTrack i)
  where
  fstTrack = secEq (reading origin) b
  sndTrack = secEq (reading origin) c

turns-over : History.Rail (cong visible turn) (restore origin false) (restore origin true)
turns-over = invEq (one-turn false true) refl

cannot-return : History.Rail (cong visible turn) (restore origin false) (restore origin false) → ⊥
cannot-return rail = true≢false (fst (one-turn false false) rail)
