{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeArchiveIdentity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no; decRec)
import PureLambdaNormal as L
import PureLambdaCompare as Syntax
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeNormalReceiptLoops

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Loops = GenerativeNormalReceiptLoops.Model K T Answers using (module At; module B)

  module Compare {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a) (V X : G.Valid s)
      {t u} (h : G.Has s A t) (k : G.Has s A u) where
    private module I = Loops.At s A using (compare; saved)
    -- Definitionally Family.normal of GenerativeNormalClassification.
    left = I.saved {L.nf t} V (R.readback V h)
    right = I.saved {L.nf u} X (R.readback X k)

    -- These are the actual normalized receipts computed from arbitrary
    -- raw programs, their chosen annotations, and their independent checks.
    ReceiverLoops = (γ : Loops.B.I.World (Loops.B.worlds s)) → snd right γ ≡ snd right γ
    paths : (left ≡ right) ≃ ((L.nf t ≡ L.nf u) × ReceiverLoops)
    paths = I.compare {L.nf t} {L.nf u} V X (R.readback V h) (R.readback X k)

    -- Selecting a specific winding can be required by a receiver.
    select : (code : L.nf t ≡ L.nf u) (winding : ReceiverLoops) →
      Σ[ trace ∈ left ≡ right ] (fst paths trace ≡ (code , winding))
    select code winding = invEq paths (code , winding) , secEq paths (code , winding)

    -- A choice of authored origins suffices to decide existence and
    -- return a comparison. The positive answer can have other paths.
    decide : Dec (left ≡ right)
    decide = decRec (λ code → yes (fst (select code (λ _ → refl))))
      (λ deny → no (λ trace → deny (cong fst trace))) (Syntax.nfDiscrete (L.nf t) (L.nf u))

