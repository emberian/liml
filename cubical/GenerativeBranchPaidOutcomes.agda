{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchPaidOutcomes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua; ua-unglue)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import GenerativeBranchMerge as C
import GenerativeBranchPacketAgreement
import GenerativeBranchArchive as Archive
import GenerativeSequenceRouting as Saved
import GenerativeObservationRouting as R

-- A policy may inspect every component of a terminal paid outcome.
-- Keep the map from complete plays to outcomes as part of the observation.
Paid = C.Ports.M.Paid
Outcomes = Σ[ X ∈ Type ] (X → Paid)

possible : ∀ {v} → (Paid → Type v) → Outcomes → Type v
possible policy (X , pay) = ∥ Σ[ x ∈ X ] policy (pay x) ∥₁

necessary : ∀ {v} → (Paid → Type v) → Outcomes → Type v
necessary policy (X , pay) = (x : X) → policy (pay x)

at : (p : C.Point) → C.At.Input p → Outcomes
at p x = C.At.Plays p x , C.Out.R.value (snd (C.At.on p x))

second : Outcomes
second = Bool , λ b → false , tt , b
returned : Outcomes
returned = Unit , λ _ → true , tt , tt

record Profile (p : C.Point) : Type₁ where
  field
    responses : Bool → C.At.Input p
    continuing : at p (responses false) ≡ second
    ended : at p (responses true) ≡ returned

private
  identify : ∀ {X Y : Type} (f : X → Paid) (g : Y → Paid) (e : X ≃ Y) →
    ((x : X) → f x ≡ g (fst e x)) → Path Outcomes (X , f) (Y , g)
  identify f g e rule = (ΣPathP (refl , funExt rule)) ∙
    (λ i → ua e i , λ x → g (ua-unglue e i x))

captured : Profile C.start
Profile.responses captured = C.At.Merge.old C.start C.source-shape
Profile.continuing captured = identify _ (snd second) (C.source-shape .snd .snd .fst)
  λ { (tt , (tt , false) , tt*) → refl ; (tt , (tt , true) , tt*) → refl }
Profile.ended captured = identify _ (snd returned) (C.source-shape .snd .snd .snd) λ { (tt , tt*) → refl }

Screenshot = Σ C.Point Profile

module Along {p : C.Point} (route : C.start ≡ p) where
  transported : Profile p
  transported = subst Profile route captured
  image : Screenshot
  image = p , transported

module Away {y} (clock : C.Code.address C.origin i1 ≡ y) where
  private module Move = C.Code.Capture.Resume C.origin clock
  open Along (λ i → Move.whole .fst i , Move.whole .snd i .fst) public using (transported; image)

module Recheck (receipt : Archive.Receipt R.cut (C.Code.wire C.origin)) where
  private
    module O = GenerativeBranchPacketAgreement.Model.Installed.Open R.Method Bool Unit
      (λ k _ → R.Answer k) R.table R.cut false using (reopened; matches)
    normalize : C.start ≡ (C.Ports.place (C.Code.address C.origin i1) , C.Code.packets C.origin i1)
    normalize i = C.Ports.place (C.Code.address C.origin i) , C.Code.packets C.origin i
    result : C.Point
    result = C.Ports.place (C.Code.address C.origin i1) , O.reopened C.origin receipt
    reopen : normalize i1 ≡ result
    reopen i = C.Ports.place (C.Code.address C.origin i1) , O.matches Saved.valid C.origin receipt i
  open Along (normalize ∙ reopen) public using (transported; image)
