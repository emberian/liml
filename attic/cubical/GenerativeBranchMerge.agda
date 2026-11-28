{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchMerge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import GenerativeObservationRouting as R
import GenerativeObservationPorts
import GenerativeBranchRouting as Tree
import GenerativeBranchPacket
import GenerativeBranchPacketAgreement
import GenerativeBranchArchive
import GenerativeSequenceRouting as C

module Ports = GenerativeObservationPorts.Model R.Method Bool Unit (λ k _ → R.Answer k)
module Code = GenerativeBranchPacket.Model.Installed.Open R.Method Bool Unit (λ k _ → R.Answer k) R.table R.cut false
private module Normal = GenerativeBranchPacketAgreement.Model.Installed.Open R.Method Bool Unit (λ k _ → R.Answer k) R.table R.cut false
module Out = Ports.Installed R.table using (F; To; module R)

origin = Code.seal Tree.source (R.ρ , R.origin)
Point = Σ Ports.Port Code.Payload
Branch = Σ Ports.Port Out.To

module At (p : Point) where
  private open Σ
  Input = Out.F (fst p)
  on : Input → Branch
  on v = p .snd .snd .fst v , p .snd .snd .snd v
  Plays : Input → Type
  Plays v = Out.R.Play (snd (on v))

  -- Retain the *individual* two independently supplied replies and
  -- their different spaces of subsequent complete plays.
  Shape = Σ[ left ∈ Input ] Σ[ right ∈ Input ] ((Plays left ≃ Bool) × (Plays right ≃ Unit))

  module Merge (shape : Shape) where
    old : Bool → Input
    old false = fst shape
    old true = shape .snd .fst
    fresh : Bool → Unit
    fresh _ = tt
    Grown = Pushout old fresh

    extends : (f : Grown → Branch) → Type
    extends f = (x : Input) → f (inl x) ≡ on x

    -- Identifying the two replies as one fresh case requires equality
    -- of their whole continuations. No clock in the total branch space
    -- can identify a singleton space of futures with a Boolean one.
    impossible : (f : Grown → Branch) → extends f → ⊥
    impossible f keeps = false≢true (sym (retEq collapse false) ∙
      cong (invEq collapse) (λ _ → tt) ∙ retEq collapse true)
      where
      covered : on (old false) ≡ on (old true)
      covered = sym (keeps (old false)) ∙ cong f (push false ∙ sym (push true)) ∙ keeps (old true)
      collapse : Bool ≃ Unit
      collapse = invEquiv (shape .snd .snd .fst) ∙ₑ
        pathToEquiv (cong (λ b → Out.R.Play (snd b)) covered) ∙ₑ shape .snd .snd .snd

start : Point
start = Ports.place (Code.address origin i0) , Code.packet origin

source-shape : At.Shape start
source-shape = (tt , false) , (tt , true) ,
  isoToEquiv (iso (λ p → p .snd .fst .snd) (λ b → tt , (tt , b) , tt*)
    (λ _ → refl) (λ { (tt , (tt , _) , tt*) → refl })) ,
  isoToEquiv (iso (λ _ → tt) (λ _ → tt , tt*) (λ _ → refl) (λ { (tt , tt*) → refl }))

-- The separation persists at a fresh independent normal verification,
-- and through every further clock of the original portable archive.
module Recheck (receipt : GenerativeBranchArchive.Receipt R.cut (Code.wire origin)) where
  actual : Point
  actual = Ports.place (Code.address origin i1) , Normal.reopened origin receipt

  private
    normalized : Point
    normalized = Ports.place (Code.address origin i1) , Code.packets origin i1
    leg : start ≡ normalized
    leg i = Ports.place (Code.address origin i) , Code.packets origin i
    checked : normalized ≡ actual
    checked i = Ports.place (Code.address origin i1) , Normal.matches C.valid origin receipt i

  shape : At.Shape actual
  shape = subst At.Shape (leg ∙ checked) source-shape

  open At.Merge actual shape public using (Grown; extends; impossible)

module Away {y} (clock : Code.address origin i1 ≡ y) where
  private module Resume = Code.Capture.Resume origin clock
  arrived : Point
  arrived = fst Resume.arrived , snd Resume.arrived .fst

  shape : At.Shape arrived
  shape = subst At.Shape (λ i → Resume.whole .fst i , Resume.whole .snd i .fst) source-shape

  open At.Merge arrived shape public using (Grown; extends; impossible)
