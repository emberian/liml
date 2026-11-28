{-# OPTIONS --cubical --safe --guardedness #-}
module PortableCallbackRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; fiber)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.Pushout.Base using (Pushout; inl)
import ConversionFrameGrowth
import ResidentProtocol as RP

module For {w c a t} (Sig : RP.Signature w c a) (A : RP.Signature.World Sig → Type t) where
  module Run = ConversionFrameGrowth.Resident Sig A using (Branch; Play)
  module Grow {o n r q u} {Old : Type o} (original : Old → Run.Branch)
    {New : Type n} {Rim : Type r} (left : Rim → Old) (right : Rim → New)
    (Check : Type u) (Claim : Check → (z : Pushout left right) (b : Run.Branch) → Run.Play b → Type q) where
    module Authorized (ok : Check)
      (keep : (v : Old) (play : Run.Play (original v)) → Claim ok (inl v) (original v) play) where
      module C = ConversionFrameGrowth.Resident.Chart Sig A left right (Claim ok) using (module J; module On)
      saved : C.J.Whole.Saved
      saved v = original v , keep v
      module On = C.On saved

      Image = fiber C.J.Whole.restrict saved
      Repairs = Σ (C.J.Bare.Residual (On.F.old)) On.Chosen.Evidence

      -- Pick an executable new branch at each new reply and a path
      -- from every identified old branch. Evidence must then follow
      -- these same paths for every play, including later requests.
      survives : Image ≃ Repairs
      survives = On.reconstruct

      resume : (due : Repairs) (z : Pushout left right) →
        Σ[ b ∈ Run.Branch ] ((play : Run.Play b) → Claim ok z b play)
      resume due = fst (invEq survives due)

      old-still-runs : (due : Repairs) (v : Old) →
        resume due (inl v) ≡ saved v
      old-still-runs due v j = snd (invEq survives due) j v

      -- If the refoliation identifies two old replies, the common
      -- new branch witnesses a path between their full continuations.
      merge-path : (image : Image) (a b : Rim) → right a ≡ right b →
        original (left a) ≡ original (left b)
      merge-path image a b same = snd d a ∙ cong (fst d) same ∙ sym (snd d b)
        where d = fst (fst survives image)

      incompatible : (a b : Rim) → right a ≡ right b →
        (original (left a) ≡ original (left b) → ⊥) → Image → ⊥
      incompatible a b same separate image = separate (merge-path image a b same)

    Retained : (ok : Check) → Type _
    Retained ok = (v : Old) (p : Run.Play (original v)) → Claim ok (inl v) (original v) p

    Live = Σ[ ok ∈ Check ] Σ (Retained ok) (Authorized.Image ok)

    revoked : (Check → ⊥) → Live → ⊥
    revoked deny (ok , _) = deny ok
