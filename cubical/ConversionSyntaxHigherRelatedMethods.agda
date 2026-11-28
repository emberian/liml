{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedMethods where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigher
import ConversionSyntaxHigherAdequacy
import ConversionSyntaxHigherRelation
import ConversionSyntaxRelation
import ReflectedCalculus
import ConversionSyntaxReflected as Source
import ReflectedRelationBase as B

Edge : Unit → Unit → Type
Edge _ _ = Unit

module O = B.Over Unit Edge using (Ground; GroundRel)
module H = ConversionSyntaxHigher.Over Unit Edge using (Base; Op; Pr; Pg; handoffᵒ; answerᵒ; proofᵒ)
module L = ConversionLambda.Over H.Base using (_⇒_; ε; top; pop)
module S = ReflectedCalculus.Syntax Unit Edge using
  (Key; empty; atom; _▻_; reply; bool; names; pull; lift-name; drop; gate; plug; var)
module T = ConversionLambda.Over.Language H.Base H.Op using (Term; lam; app; con; var)
module I = ConversionLambdaInterpretation.For H.Base H.Op using (Val)

-- The first ground issues one kind of ticket. The second adds a marked
-- ticket, and its proof inspector can examine that mark.
ground : Type → O.Ground ℓ-zero
ground Tickets = record
  { World = Unit ; Ticket = λ _ → Tickets ; policy = λ _ _ → tt
  ; point = λ _ → tt ; edge = λ _ _ _ → refl }

legacy = ground Unit
expanded = ground Bool
chart : O.GroundRel legacy expanded ℓ-zero
chart = record
  { WorldR = λ _ _ → Unit ; TicketR = λ _ _ b → B.Bits false b
  ; policyR = λ _ _ → tt ; pointR = λ _ → tt ; edgeR = λ _ _ _ → refl }

module F = ConversionSyntaxHigherRelation.Over.For Unit Edge legacy expanded chart using (BaseR; fundamental)
module C = ConversionSyntaxRelation.Over.For Unit Edge legacy expanded chart using (Related; at-port; at-path)
module X = ConversionSyntaxHigherAdequacy.Over.At Unit Edge legacy using (Live; meaning)
module Y = ConversionSyntaxHigherAdequacy.Over.At Unit Edge expanded using (Live; meaning)
module Old = ConversionLambdaInterpretation.For.Model H.Base H.Op X.Live X.meaning using (eval)
module New = ConversionLambdaInterpretation.For.Model H.Base H.Op Y.Live Y.meaning using (eval)
module R = ConversionLambdaInterpretation.For.Relation H.Base H.Op X.Live Y.Live F.BaseR using (Related)
module Left = ConversionSyntaxHigherAdequacy.Over.At.Tree Unit Edge legacy using (Answer; Play; value)
module Right = ConversionSyntaxHigherAdequacy.Over.At.Tree Unit Edge expanded using (Play; value)

site : S.Key S.empty
site = S.atom tt
Frame = S.empty S.▻ S.reply site
next : S.Key Frame
next = S.atom tt
output = S.bool (S.names S.empty)
tail-output = S.pull output (S.lift-name (S.drop {a = S.reply site}))

Warrant = H.Pr S.empty (S.reply (S.gate site site))
Candidate = H.Pr Frame (S.pull (S.reply site) S.drop)
Verdict = H.Pr Frame (S.pull tail-output (S.plug next))
Method = Candidate L.⇒ Verdict
Script = H.Pg S.empty site output

-- The conversion receives the inspector as an argument. Its callback
-- passes the newly received proof to that inspector before returning.
classify : T.Term L.ε (Method L.⇒ Warrant L.⇒ Script)
classify = T.lam (T.lam
  (T.app (T.app (T.con (H.handoffᵒ {x = site} {a = output} Source.instrument site next)) (T.var L.top))
    (T.app (T.con (H.answerᵒ {x = next} {a = tail-output}))
      (T.app (T.var (L.pop L.top)) (T.con (H.proofᵒ (S.var {a = S.reply site})))))))

legacy-method : I.Val X.Live Method
legacy-method proof row = lift false
expanded-method : I.Val Y.Live Method
expanded-method proof row = lift (proof row)

methods-related : R.Related Method legacy-method expanded-method
methods-related p q related γ δ e = lift (related γ δ e)

old = Old.eval classify tt* legacy-method (λ _ → tt) tt*
new = New.eval classify tt* expanded-method (λ _ → false) tt*
module Trace = ConversionSyntaxRelation.Over.For.T Unit Edge legacy expanded chart output {tt*} {tt*} tt* using (ProgramR; AnswerLifts; RightLifts; lift-right; PlayR; valueR)

abstract
  comparison : Trace.ProgramR tt old new
  comparison = F.fundamental classify tt* tt* tt*
    legacy-method expanded-method methods-related (λ _ → tt) (λ _ → false) (λ _ _ _ → B.ffR) tt* tt* tt*

offer : ∀ {x y s o u} (h : C.Related {x} {y} s o u) (v : Left.Answer x o) → Trace.AnswerLifts h v
offer (C.at-port tag witness) v = false , B.ffR
offer (C.at-path d square) _ = tt* , tt*

replay : (run : Left.Play old) → Trace.RightLifts comparison run
replay = Trace.lift-right offer comparison

legacy-observation : (run : Left.Play old) → lower (Left.value old run) ≡ false
legacy-observation run = refl

expanded-observation : (ticket : Bool) → lower (Right.value new (ticket , tt*)) ≡ ticket
expanded-observation ticket = refl

-- An actual marked reply exposes the expanded inspector's new behavior.
-- No pair of executions related by the higher-order theorem can yield it.
marked-unmatched : (run : Left.Play old) → Trace.PlayR comparison run (true , tt*) → ⊥
marked-unmatched run h = false≢true (B.sameBit (lower
  (Trace.valueR {d = comparison} {ρ = run} {τ = true , tt*} h)))
