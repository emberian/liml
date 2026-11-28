{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffClockClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; ⊕-Path; ⊕-comm; ⊕-invol; module BoolReflection)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂; ¬nil≡cons)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Properties using (isEmbeddingFstΣProp)
open import Cubical.HITs.PropositionalTruncation.Base using (squash₁)
import ConversionFrameArchiveFlight as Recorded
import ConversionFrameFlight as Clock
import ConversionFrameFlightAdmission as Packed
import GenerativeNativeHandoffClock as Native
import GenerativeRequestEcho
import TicketCompilation as T
import TwoPort as Port

Edge = Port.standard ≡ Port.standard

private
  underlying : Edge ≃ (Bool ≡ Bool)
  underlying = cong Port.Address , isEmbeddingFstΣProp (λ _ → squash₁)

  twice : (x b : Bool) → (x ⊕ b) ⊕ b ≡ x
  twice x b = cong (_⊕ b) (⊕-comm x b) ∙ ⊕-comm (b ⊕ x) b ∙ ⊕-invol b x

  tab : (p : Bool ≡ Bool) (b : Bool) → transport p b ≡ transport p false ⊕ b
  tab p b i = BoolReflection.categorize p i b

-- The cardinality certificate of a two-port chart is mere. Its actual
-- clock is therefore determined by where it carries one named address.
one-address : (p q : Edge) (b : Bool) →
  subst Port.Address p b ≡ subst Port.Address q b → p ≡ q
one-address p q b same =
  sym (retEq underlying p) ∙ cong (invEq underlying)
    (BoolReflection.⊕-complete P ∙ cong ⊕-Path low ∙ sym (BoolReflection.⊕-complete Q)) ∙ retEq underlying q
  where
  P = cong Port.Address p
  Q = cong Port.Address q
  low = sym (twice (transport P false) b)
      ∙ cong (_⊕ b) (sym (tab P b) ∙ same ∙ tab Q b)
      ∙ twice (transport Q false) b

letters : Bool → Clock.Word
letters false = []
letters true = true ∷ []

reify : Edge → Clock.Word
reify p = letters (subst Port.Address p false)

-- Even an externally supplied higher path at this particular interface
-- has a finite representative. A native word can still retain many
-- different written histories for the same path.
private
  letters-law : (tag : Bool) → subst Port.Address (Clock.physical (letters tag)) false ≡ tag
  letters-law false = Clock.action [] false
  letters-law true = Clock.action (true ∷ []) false

reify-clock : (p : Edge) → Clock.physical (reify p) ≡ p
reify-clock p = one-address _ p false (letters-law (subst Port.Address p false))

two-classes : Edge ≃ Bool
two-classes = isoToEquiv (iso (λ p → subst Port.Address p false) (λ b → Clock.physical (letters b))
  letters-law reify-clock)

module Experiment (sent a : ℕ) where
  private
    n = fst (Packed.decode a)
    b = snd (Packed.decode a)
    module R (p : Edge) = GenerativeRequestEcho.Handoff.Captured.Reopen
      Port.TwoPort T.Ticket Port.standard (Native.decode sent) p using (output; output-β)

  number : Edge → ℕ
  number p = T.encode (R.output p (Native.decode a))

  private
    low-bit : (p : Edge) → snd (Packed.decode (number p)) ≡ subst Port.Address (sym p) b
    low-bit p = cong (λ v → snd (Packed.decode (T.encode v)))
      (R.output-β p (Native.decode a) ∙ T.carry (sym p) n b)
      ∙ cong snd (Packed.decode-pack (n , subst Port.Address (sym p) b))

  -- Read one concrete callback value, even if its high payload differs
  -- from the issued warrant. It separates all *semantic* route classes.
  result-reflects-clock : (p q : Edge) → number p ≡ number q → p ≡ q
  result-reflects-clock p q same = cong sym (one-address (sym p) (sym q) b
    (sym (low-bit p) ∙ cong (λ z → snd (Packed.decode z)) same ∙ low-bit q))

  reify-result : (p : Edge) → Native.Run.output (reify p) sent a ≡ number p
  reify-result p = cong number (reify-clock p)

  -- Reading the saved stamp is strictly finer: its second field
  -- determines every written letter, including silent clock steps.
  stamp-reflects-word : (u v : Clock.Word) (home : Bool) (key : ℕ) →
    Native.Run.stamp u sent home key ≡ Native.Run.stamp v sent home key → u ≡ v
  stamp-reflects-word u v home key same = Recorded.faithful u v (cons-inj₁ (cons-inj₂ same))

  idle-callback : Native.Run.output [] sent a ≡ Native.Run.output (false ∷ []) sent a
  idle-callback = refl

  idle-stamp : (home : Bool) (key : ℕ) →
    Native.Run.stamp [] sent home key ≡ Native.Run.stamp (false ∷ []) sent home key → ⊥
  idle-stamp home key h = ¬nil≡cons (stamp-reflects-word [] (false ∷ []) home key h)
