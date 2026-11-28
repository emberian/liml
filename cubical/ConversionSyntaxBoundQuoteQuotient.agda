{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBoundQuoteQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv; invEq)
open import Cubical.Foundations.HLevels using (isSet×; isOfHLevelRetract; isPropΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; isSetBool)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ)
open import Cubical.Data.List using (List; []; _∷_; isOfHLevelList)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as Tr
import ConversionSyntaxBoundQuote as Quote
import ConversionSyntaxBoundTable
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import ReflectedFreeTheorems
import ReflectedProgram
import ReflectedRelationBase

-- Observation exposes the chronological channels, every visible crossing,
-- and the Boolean result. The query's raw warrant stays inside the resident.
module For (X : Type₀) (warrant : X) where
  module V = Quote.Opaque X warrant
  open V using (Event; request; tick; Result; trace)
  module P = V.P
  module Single = ConversionSyntaxBoundTable.OneTicket Unit (λ _ _ → Unit)
  module H = ReflectedProgram.ClockReceipt
  module K = Single.K
  module S = Single.S

  Summary = List Event × Bool
  Subject = P.Program Result tt
  Code = K.Code H.Γ H.clock V.out

  read : (p : Subject) → P.Play p → Summary
  read p ρ = trace p ρ , lower (P.value p ρ)

  Agrees : Subject → Subject → Type₀
  Agrees p q = (ρ : P.Play p) (τ : P.Play q) → read p ρ ≡ read q τ

  run : Code → Subject
  run s = V.R.run s V.env

  uniform : (s : Code) → Agrees (run s) (run s)
  uniform s ρ τ i = V.uniform-trace s ρ τ i , V.uniform s ρ τ i

  -- Every target resident admits an actual run in this inhabited ground.
  -- The chosen ticket is a warrant the caller already had.
  sample : (p : Subject) → P.Play p
  sample (P.ret _) = tt*
  sample (P.call (V.R.query _ _) k) = warrant , sample (k warrant)
  sample (P.call (V.R.travel _ _) k) = tt* , sample (k tt*)

  summary : Subject → Summary
  summary p = read p (sample p)

  private
    event-index : Event → ℕ
    event-index (request C.instrument) = 0
    event-index (request C.editor) = 1
    event-index tick = 2

    index-event : ℕ → Event
    index-event zero = request C.instrument
    index-event (suc zero) = request C.editor
    index-event (suc (suc _)) = tick

    index-section : (e : Event) → index-event (event-index e) ≡ e
    index-section (request C.instrument) = refl
    index-section (request C.editor) = refl
    index-section tick = refl

    summary-set : isSet Summary
    summary-set = isSet× (isOfHLevelList 0 (isOfHLevelRetract 2 event-index index-event index-section isSetℕ)) isSetBool

    module Free = ReflectedFreeTheorems.For Unit (λ _ _ → Unit)
    module Cross = ConversionSyntaxRelation.Over.For Unit (λ _ _ → Unit)
      Single.ground V.ground (Free.indiscrete Single.ground V.ground)

    one-env : Single.R.M.Env H.Γ
    one-env = tt* , tt
    environments : Cross.K.envR H.Γ one-env V.env
    environments = tt* , tt*

    module T = Cross.T V.out {one-env} {V.env} environments
    module Pair = Quote.Receipts Single.R.signature V.R.signature Cross.bridge Single.Bits Result
      (Cross.Old.resultR V.out {one-env} {V.env} environments)

    one-mark : ∀ {x} → Single.R.Op x → Event
    one-mark (Single.R.query tag _) = request tag
    one-mark (Single.R.travel _ _) = tick
    module Marks = Pair.Marks one-mark V.mark

    total : Pair.Total
    total (Cross.at-port _ _) _ _ = tt*
    total (Cross.at-path _ _) _ _ = tt*

    respects : Marks.Respects
    respects (Cross.at-port _ _) = refl
    respects (Cross.at-path _ _) = refl

    one-read : (p : Single.Program) → Single.P.Play p → Summary
    one-read p ρ = Marks.Left.trace p ρ , lower (Single.P.value p ρ)

  -- A source resident has the same marks and result on *any* two runs in
  -- the one-ticket and opaque grounds; reply witnesses can differ throughout.
  compare-grounds : (s : Code) (ρ : Single.P.Play (Single.R.run s one-env)) (τ : P.Play (run s)) →
                    one-read (Single.R.run s one-env) ρ ≡ read (run s) τ
  compare-grounds s ρ τ i = Marks.same-trace total respects d ρ τ i ,
    ReflectedRelationBase.sameBit (lower (T.valueR {d = d} {ρ = ρ} {τ = τ} (Pair.all-plays total d ρ τ))) i
    where d = Cross.fundamental s {one-env} {V.env} environments

  private
    linear : List Event → Bool → Single.Program
    linear [] b = Single.P.ret (lift b)
    linear (request tag ∷ es) b = Single.P.call (Single.R.query tag (tt , tt , λ _ → tt)) (λ _ → linear es b)
    linear (tick ∷ es) b = Single.P.call (Single.R.travel tt refl) (λ _ → linear es b)

    linear-play : (es : List Event) (b : Bool) → Single.P.Play (linear es b)
    linear-play [] b = tt*
    linear-play (request tag ∷ es) b = tt , linear-play es b
    linear-play (tick ∷ es) b = tt* , linear-play es b

    linear-read : (es : List Event) (b : Bool) → one-read (linear es b) (linear-play es b) ≡ (es , b)
    linear-read [] b = refl
    linear-read (request tag ∷ es) b i = (request tag ∷ fst (linear-read es b i)) , snd (linear-read es b i)
    linear-read (tick ∷ es) b i = (tick ∷ fst (linear-read es b i)) , snd (linear-read es b i)

  -- Reuse the one-ticket author's dependent warrant/exit handling. Its
  -- exact source tree becomes a uniform implementation for every X.
  emit : Summary → Code
  emit (es , b) = Single.reify H.clock H.permit (linear es b)

  emit-runs : (z : Summary) (τ : P.Play (run (emit z))) → read (run (emit z)) τ ≡ z
  emit-runs z@(es , b) τ = sym (compare-grounds (emit z) ρ τ) ∙ carrier ∙ linear-read es b
    where
    agreement = sym (Single.section H.clock H.permit (linear es b) one-env)
    ρ = subst Single.P.Play agreement (linear-play es b)
    carrier : one-read (Single.R.run (emit z) one-env) ρ ≡ one-read (linear es b) (linear-play es b)
    carrier i = one-read (agreement (~ i)) (subst-filler Single.P.Play agreement (linear-play es b) (~ i))

  VisibleQuote : Subject → Type₀
  VisibleQuote p = Σ[ s ∈ Code ] Agrees (run s) p

  necessary : (p : Subject) → VisibleQuote p → Agrees p p
  necessary p (s , agrees) ρ τ = sym (agrees (sample (run s)) ρ) ∙ agrees (sample (run s)) τ

  reify-uniform : (p : Subject) → Agrees p p → VisibleQuote p
  reify-uniform p same = emit (summary p) , (λ ρ τ → emit-runs (summary p) ρ ∙ same (sample p) τ)

  quotable : (p : Subject) → Tr.∥ VisibleQuote p ∥₁ ≃ Agrees p p
  quotable p = propBiimpl→Equiv Tr.squash₁ prop (Tr.rec prop (necessary p)) (λ h → Tr.∣ reify-uniform p h ∣₁)
    where prop = isPropΠ λ ρ → isPropΠ λ τ → summary-set (read p ρ) (read p τ)

  Relation : Code → Code → Type₀
  Relation s t = Agrees (run s) (run t)
  Classes = Code Q./ Relation

  private
    report : Classes → Summary
    report = Q.rec summary-set (λ s → summary (run s)) (λ s t h → h (sample (run s)) (sample (run t)))

    reconstruct : Summary → Classes
    reconstruct z = Q.[ emit z ]

    rebuild : (w : Classes) → reconstruct (report w) ≡ w
    rebuild = Q.elimProp (λ w → Q.squash/ _ w) λ s → Q.eq/ _ s
      (λ ρ τ → emit-runs (summary (run s)) ρ ∙ uniform s (sample (run s)) τ)

  quotient : Classes ≃ Summary
  quotient = isoToEquiv (iso report reconstruct (λ z → emit-runs z (sample (run (emit z)))) rebuild)
