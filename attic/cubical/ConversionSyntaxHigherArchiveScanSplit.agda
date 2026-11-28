{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveScanSplit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; equivΠCod; fiber)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd; Σ-cong-equiv-fst; Σ-contractFst; fiberProjEquiv)
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReplayScan as Scan

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module S = Scan.Source Atom Edge

  module Growth {m} (Old : S.O.Ground m) (Fresh : S.O.Ground.World Old → Type m) where
    private module R = S.Growth Old Fresh
    open R using (Event; Report; Clear; clear; found)

    Detected : Report → Type m
    Detected r = Σ[ j ∈ ℕ ] Σ[ e ∈ Event ] r ≡ found j e

    -- The offset and dependent event both vary along the detector path.
    -- The total space of possible reports of a fixed detection is
    -- contractible even when its events have nontrivial loop spaces.
    private
      classify : (r : Report) → Clear r ⊎ Detected r
      classify clear = inl tt*
      classify (found j e) = inr (j , e , refl)

      classified : (r : Report) → isContr (Clear r ⊎ Detected r)
      classified r .fst = classify r
      classified clear .snd (inl x) = refl
      classified (found j e) .snd (inl x) = Empty.rec (lower x)
      classified r .snd (inr (j , e , p)) =
        J (λ z h → classify z ≡ inr (j , e , sym h)) refl (sym p)

    module Images {s o} {Image : Type s} (report : Image → Report)
                  (Origins : Image → Type o)
                  (exact : (b : Image) → Origins b ≃ Clear (report b)) where
      Inherited = Σ Image Origins
      NewlyDetected = Σ[ b ∈ Image ] Detected (report b)

      private
        Tag : Image → Type (ℓ-max o m)
        Tag b = Origins b ⊎ Detected (report b)

      partition : (b : Image) → isContr (Origins b ⊎ Detected (report b))
      partition b = isOfHLevelRespectEquiv 0
        (⊎-equiv (invEquiv (exact b)) (idEquiv _)) (classified (report b))

      module _ {q} (P : Image → Type q) where
        private
          extend-along-tag : (b : Image) → Iso (P b) (Tag b → P b)
          Iso.fun (extend-along-tag b) v _ = v
          Iso.inv (extend-along-tag b) f = f (partition b .fst)
          Iso.rightInv (extend-along-tag b) f i t = f (partition b .snd t i)
          Iso.leftInv (extend-along-tag b) _ = refl

          domains : Iso ((b : Image) → Tag b → P b)
            (((i : Inherited) → P (i .fst)) × ((j : NewlyDetected) → P (j .fst)))
          Iso.fun domains f = (λ i → f (i .fst) (inl (i .snd))) , (λ j → f (j .fst) (inr (j .snd)))
          Iso.inv domains (g , h) b (inl o) = g (b , o)
          Iso.inv domains (g , h) b (inr d) = h (b , d)
          Iso.rightInv domains f = refl
          Iso.leftInv domains f = funExt λ b → funExt λ { (inl _) → refl ; (inr _) → refl }

          witnesses : Iso (Σ[ b ∈ Image ] (Tag b × P b))
            ((Σ[ i ∈ Inherited ] P (i .fst)) ⊎ (Σ[ j ∈ NewlyDetected ] P (j .fst)))
          Iso.fun witnesses (b , inl old , proof) = inl ((b , old) , proof)
          Iso.fun witnesses (b , inr d , proof) = inr ((b , d) , proof)
          Iso.inv witnesses (inl ((b , old) , proof)) = b , inl old , proof
          Iso.inv witnesses (inr ((b , d) , proof)) = b , inr d , proof
          Iso.rightInv witnesses (inl _) = refl
          Iso.rightInv witnesses (inr _) = refl
          Iso.leftInv witnesses (b , inl old , proof) = refl
          Iso.leftInv witnesses (b , inr d , proof) = refl

        box : ((b : Image) → P b) ≃
              (((i : Inherited) → P (i .fst)) × ((j : NewlyDetected) → P (j .fst)))
        box = equivΠCod (λ b → isoToEquiv (extend-along-tag b))
              ∙ₑ isoToEquiv domains

        diamond : (Σ Image P) ≃
                  ((Σ[ i ∈ Inherited ] P (i .fst)) ⊎ (Σ[ j ∈ NewlyDetected ] P (j .fst)))
        diamond = Σ-cong-equiv-snd (λ b → invEquiv (Σ-contractFst {B = λ _ → P b} (partition b)))
                  ∙ₑ isoToEquiv witnesses

        restrict : ((b : Image) → P b) → ((i : Inherited) → P (i .fst))
        restrict f i = f (i .fst)

        -- Fix the old section, including its evidence. A coherent extension
        -- carries a path back to that particular section on restriction.
        extensions : (old : (i : Inherited) → P (i .fst)) →
          fiber restrict old ≃ ((j : NewlyDetected) → P (j .fst))
        extensions old = Σ-cong-equiv-fst {B = λ u → u .fst ≡ old} box
          ∙ₑ invEquiv (fiberProjEquiv _ (λ _ → (j : NewlyDetected) → P (j .fst)) old)
