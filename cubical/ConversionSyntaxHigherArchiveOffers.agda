{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveOffers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt; tt*)
import ConversionSyntaxHigherArchiveExample as Archive
import ConversionSyntaxHigherExample as Live
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxHigherExampleContinuation as F

module A = Archive.A
module L = A.L
module T = A.T
module P = A.Tree

-- Observe the outgoing authority before the next vat answers. Every
-- completing execution also returns a name and a terminal cut.
Names : D.World → Type
Names _ = D.World

FinishesAt : D.World → A.Running Names → Type
FinishesAt w (_ , p) = (ρ : P.Play p) → F.H.readAt p ρ ≡ (w , w)

script : Live.T.Term Live.L.ε (Live.H.Pg F.Γ F.now F.output)
script = Live.T.con (Live.H.quoteᵒ F.resident)
prompt : D.M.Env F.Γ → A.Prompt
prompt γ = A.launch script γ

module Chosen (γ : D.M.Env F.Γ) (v : D.Ticket (D.M.val-key F.now γ)) where
  module Actual = F.Capture γ v
  w = D.M.val-key F.now γ
  j = prompt γ
  document = Archive.recorded j 1 Actual.prefix
  opened = Archive.open-record j 1 Actual.prefix

  abstract
    next-warrant : F.classifyNext opened ≡ snd γ v
    next-warrant = cong F.classifyNext (Archive.exact j 1 Actual.prefix) ∙ Actual.source-next

    same-machine : opened ≡ (w , Actual.resumed)
    same-machine = Archive.exact j 1 Actual.prefix ∙ (λ i → w , Actual.Saved.at-original-cut (~ i))

  final : FinishesAt w opened
  final = subst (FinishesAt w) (sym same-machine) Actual.final-observation

  complete : D.Ticket w → P.Play (snd opened)
  complete answer = subst (λ r → P.Play (snd r)) (sym same-machine) (Actual.complete answer)

module Known = Chosen F.new-row (inl tt)
module Fresh = Chosen F.new-row (inr tt)

-- A closed λ-client uses a single packed-archive interface for both.
-- Origin, current row, first warrant, checkpoint depth, and every final
-- result agree. The closed programs differ in the authority they issue.
separate : A.evaluate Known.document ≡ A.evaluate Fresh.document → ⊥
separate p = false≢true (sym Known.next-warrant
  ∙ cong (λ snap → F.classifyNext (A.open-image snap)) p ∙ Fresh.next-warrant)

inequivalent : Known.document T.≈ Fresh.document → ⊥
inequivalent p = separate (A.Eval.invariant p tt*)

same-final : (ρ : P.Play (snd Known.opened)) (τ : P.Play (snd Fresh.opened)) →
  F.H.readAt (snd Known.opened) ρ ≡ F.H.readAt (snd Fresh.opened) τ
same-final ρ τ = Known.final ρ ∙ sym (Fresh.final τ)

-- Even storing the original code, launching row, depth, and actual final
-- observation cannot reconstruct the warrant that this continuation sends.
no-summary : (read : A.Prompt → ℕ → (D.World × D.World) → Bool) →
  ((γ : D.M.Env F.Γ) (v : D.Ticket (D.M.val-key F.now γ))
    (ρ : P.Play (snd (Chosen.opened γ v))) →
    read (prompt γ) 1 (F.H.readAt (snd (Chosen.opened γ v)) ρ) ≡ F.classifyNext (Chosen.opened γ v)) → ⊥
no-summary read correct = false≢true (sym Known.next-warrant
  ∙ sym (correct F.new-row (inl tt) ρ)
  ∙ cong (read (prompt F.new-row) 1) (same-final ρ τ)
  ∙ correct F.new-row (inr tt) τ ∙ Fresh.next-warrant)
  where
  ρ = Known.complete (inl tt)
  τ = Fresh.complete (inl tt)

legacy-misses : (v : D.Ticket D.old-cut) →
  F.classifyNext (Chosen.opened F.old-row v) ≡ F.classifyNext Fresh.opened → ⊥
legacy-misses v eq = false≢true (sym (Chosen.next-warrant F.old-row v) ∙ eq ∙ Fresh.next-warrant)

-- For the two admitted histories at this prompt, one observed bit is
-- sufficient to reconstruct which packed λ-term was saved. Thus this
-- observation decides precisely the program equation on this family.
ticket-for : Bool → D.Ticket D.new-cut
ticket-for false = inl tt
ticket-for true = inr tt

ticket-of-tag : (v : D.Ticket D.new-cut) → ticket-for (D.classify-tag D.new-cut v) ≡ v
ticket-of-tag (inl tt) = refl
ticket-of-tag (inr tt) = refl

module Recover (v : D.Ticket D.new-cut) where
  module Run = Chosen F.new-row v
  receipt-from-warrant : ticket-for (F.classifyNext Run.opened) ≡ v
  receipt-from-warrant = cong ticket-for Run.next-warrant ∙ ticket-of-tag v

document-for : D.Ticket D.new-cut → T.Term L.ε (L.ground (A.packed Names))
document-for = Chosen.document F.new-row
next : D.Ticket D.new-cut → Bool
next v = F.classifyNext {V = Names} (Chosen.opened F.new-row v)

equation-from-warrant : ∀ v u → next v ≡ next u → document-for v T.≈ document-for u
equation-from-warrant v u e = subst (λ z → document-for v T.≈ document-for z)
  (sym (Recover.receipt-from-warrant v) ∙ cong ticket-for e ∙ Recover.receipt-from-warrant u) T.eq-refl

warrant-from-equation : ∀ v u → document-for v T.≈ document-for u → next v ≡ next u
warrant-from-equation v u e = cong (λ snap → F.classifyNext (A.open-image snap)) (A.Eval.invariant e tt*)

-- The predicate may inspect the entire packed machine with its proof.
-- Once its inherited case is supplied, the complete residual obligation
-- is a single proof at the actual fresh document, in the same family.
module Obligations {k} (Φ : A.Packed Names → Type k) where
  at : D.Ticket D.new-cut → Type k
  at v = Φ (A.evaluate (document-for v))

  assemble : at (inl tt) × at (inr tt) → (v : D.Ticket D.new-cut) → at v
  assemble (old , new) (inl tt) = old
  assemble (old , new) (inr tt) = new

  all : ((v : D.Ticket D.new-cut) → at v) ≃ (at (inl tt) × at (inr tt))
  all = isoToEquiv (iso (λ f → f (inl tt) , f (inr tt)) assemble
    (λ _ → refl) (λ f → funExt λ { (inl tt) → refl ; (inr tt) → refl }))
