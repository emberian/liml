{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveInspection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (idIso)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt; tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigherArchivePortalEmbedding as Embedding
import ConversionSyntaxHigherArchiveOffers as Offers
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxHigherExampleContinuation as F

private module A = Offers.A using (u; Base; Op; Value; actual; packed; running; Packed; resumeᵒ; evaluate; open-image; module T; module I; module Eval)

data Base : Type A.u where
  archive : A.Base → Base
  bit : Base

module L = ConversionLambda.Over Base
open L using (ground; _⇒_)
private module Old = Embedding.Between A.Base Base archive using (sort; module Syntax; module Values)

Flag = ground bit
Packed Running : (D.World → Type) → L.Sort
Packed B = ground (archive (A.packed B))
Running B = ground (archive (A.running B))

-- The instruction reveals just the outgoing warrant. Returns and
-- clock-travel instructions report false. No reply is supplied and the
-- suspended machine never runs ahead to find a later request.
data Op : L.Sort → Type A.u where
  archiveᵒ : ∀ {A} → A.Op A → Op (Old.sort A)
  head-warrantᵒ : (B : D.World → Type) → Op (Running B ⇒ Flag)
  bitᵒ : Bool → Op Flag
  ifᵒ : (A : L.Sort) → Op (Flag ⇒ A ⇒ A ⇒ A)

module T = L.Language Op
module I = ConversionLambdaInterpretation.For Base Op
module Embed = Old.Syntax A.Op Op archiveᵒ
Value : Base → Type A.u
Value (archive a) = A.Value a
Value bit = Lift {j = A.u} Bool

private module Transport = Old.Values A.Op Op A.Value Value (λ _ → idIso) using (up; env; exact)

choose : ∀ {u} {A : Type u} → Bool → A → A → A
choose true t f = t
choose false t f = f

actual : ∀ {S} → Op S → I.Val Value S
actual (archiveᵒ {A} c) = Transport.up A (A.actual c)
actual (head-warrantᵒ _) p = lift (F.classifyNext (lower p))
actual (bitᵒ b) = lift b
actual (ifᵒ _) b = choose (lower b)

module Eval = I.Model Value actual
Closed = T.Term L.ε
eval : ∀ {S} → Closed S → I.Val Value S
eval t = Eval.eval t tt*

embed-exact : ∀ {Γ S} (t : A.T.Term Γ S) (γ : A.I.Env A.Value Γ) →
  Transport.up S (A.Eval.eval t γ) ≡ Eval.eval (Embed.term t) (Transport.env Γ γ)
embed-exact = Transport.exact archiveᵒ A.actual actual (λ _ → refl)

inspect : (B : D.World → Type) → Closed (Packed B ⇒ Flag)
inspect B = T.lam (T.app (T.con (head-warrantᵒ B))
                         (T.app (T.con (archiveᵒ (A.resumeᵒ B))) (T.var L.top)))

document : D.Ticket D.new-cut → Closed (Packed Offers.Names)
document v = Embed.term (Offers.document-for v)

read : D.Ticket D.new-cut → Closed Flag
read v = T.app (inspect Offers.Names) (document v)

read-warrant : (v : D.Ticket D.new-cut) → lower (eval (read v)) ≡ Offers.next v
read-warrant v = cong (λ a → F.classifyNext (A.open-image a)) (sym (embed-exact (Offers.document-for v) tt*))

read-tag : (v : D.Ticket D.new-cut) → lower (eval (read v)) ≡ D.classify-tag D.new-cut v
read-tag v = read-warrant v ∙ Offers.Chosen.next-warrant F.new-row v

distinguishes : read (inl tt) T.≈ read (inr tt) → ⊥
distinguishes e = false≢true (sym (read-tag (inl tt)) ∙ cong lower (Eval.invariant e tt*) ∙ read-tag (inr tt))

-- This decoder contains the two original closed source terms beneath a
-- binder. Its input is the single observed bit.
select : Closed (Flag ⇒ Packed Offers.Names)
select = T.lam (T.app (T.app (T.app (T.con (ifᵒ (Packed Offers.Names))) (T.var L.top))
                             (T.rename T.wk (document (inr tt))))
                      (T.rename T.wk (document (inl tt))))

select-value : (b : Bool) → eval select (lift b) ≡ eval (document (Offers.ticket-for b))
select-value true = Eval.weaken {A = Flag} (document (inr tt)) tt* (lift true)
select-value false = Eval.weaken {A = Flag} (document (inl tt)) tt* (lift false)

recover-ticket : (v : D.Ticket D.new-cut) → Offers.ticket-for (lower (eval (read v))) ≡ v
recover-ticket v = cong Offers.ticket-for (read-tag v) ∙ Offers.ticket-of-tag v

-- This comparison is at the complete packed archive type, including its
-- origin, receipt, stored machine and reload proof.
roundtrip : (v : D.Ticket D.new-cut) → eval (T.app select (read v)) ≡ eval (document v)
roundtrip v = select-value (lower (eval (read v))) ∙ cong (λ w → eval (document w)) (recover-ticket v)

-- A caller can also start with an authored Boolean literal, select the
-- corresponding stored program, and recover that literal by resuming it.
bit-roundtrip : (b : Bool) →
  lower (eval (T.app (inspect Offers.Names) (T.app select (T.con (bitᵒ b))))) ≡ b
bit-roundtrip b = cong (λ d → lower (eval (inspect Offers.Names) d)) (select-value b)
  ∙ read-tag (Offers.ticket-for b) ∙ tag-ticket b
  where
  tag-ticket : (v : Bool) → D.classify-tag D.new-cut (Offers.ticket-for v) ≡ v
  tag-ticket false = refl
  tag-ticket true = refl

-- Selecting the original source literal by the observed bit recovers
-- its object-language conversion class. The conditional's execution
-- law above is a theorem of the model; the core conversion is βη.
selected-source : (v : D.Ticket D.new-cut) →
  Offers.document-for (Offers.ticket-for (lower (eval (read v)))) A.T.≈ Offers.document-for v
selected-source v = subst (λ w → Offers.document-for w A.T.≈ Offers.document-for v)
                          (sym (recover-ticket v)) A.T.eq-refl

-- βη alone cannot replace execution of an instruction in this signature.
-- Interpret the same syntax with a head operation that always reports
-- false; every βη derivation must remain valid in this model too.
private
  masked : ∀ {S} → Op S → I.Val Value S
  masked (head-warrantᵒ _) _ = lift false
  masked (archiveᵒ {S} c) = Transport.up S (A.actual c)
  masked (bitᵒ b) = lift b
  masked (ifᵒ _) b = choose (lower b)

  module Mask = I.Model Value masked

  masked-archive : (v : D.Ticket D.new-cut) →
    A.evaluate (Offers.document-for v) ≡ Mask.eval (document v) tt*
  masked-archive v = Transport.exact archiveᵒ A.actual masked (λ _ → refl) (Offers.document-for v) tt*

  masked-result : Mask.eval (T.app select (read (inr tt))) tt* ≡ A.evaluate (Offers.document-for (inl tt))
  masked-result = Mask.weaken {A = Flag} (document (inl tt)) tt* (lift false) ∙ sym (masked-archive (inl tt))

requires-instruction-semantics : T.app select (read (inr tt)) T.≈ document (inr tt) → ⊥
requires-instruction-semantics e =
  Offers.separate (sym masked-result ∙ Mask.invariant e tt* ∙ sym (masked-archive (inr tt)))

-- Any summary from which an inspector recovers this bit on just these
-- reachable receipts already admits Bool as a retract.
module Minimum {u} (S : Type u) (save : A.Packed Offers.Names → S) (observe : S → Bool)
    (faithful : (v : D.Ticket D.new-cut) → observe (save (eval (document v))) ≡ lower (eval (read v))) where
  section : Bool → S
  section b = save (eval (document (Offers.ticket-for b)))

  retract : (b : Bool) → observe (section b) ≡ b
  retract true = faithful (inr tt) ∙ read-tag (inr tt)
  retract false = faithful (inl tt) ∙ read-tag (inl tt)

  distinct : section false ≡ section true → ⊥
  distinct p = false≢true (sym (retract false) ∙ cong observe p ∙ retract true)
