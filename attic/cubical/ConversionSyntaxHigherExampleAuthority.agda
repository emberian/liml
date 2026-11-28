{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherExampleAuthority where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; not)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxHigherExampleContinuation as F
import ConversionSyntaxHigherRelatedHead
import ConversionSyntaxRelation

module C = ConversionSyntaxRelation.Over.For D.Atom D.Edge D.ground D.ground D.chart
historical : D.M.Env F.Γ
historical = D.old-row , λ _ → true

-- The new issuer recognizes a fresh ticket. On every ticket that has
-- an old preimage it must issue the chart's translation of the old grant.
rows-related : C.K.envR F.Γ historical F.new-row
rows-related = D.rows-related , (λ u v match → cong (D.classify-tag D.new-cut) match)

module Head = ConversionSyntaxHigherRelatedHead.Over.Between.At
  D.Atom D.Edge D.ground D.ground D.chart F.output historical F.new-row rows-related
module T = C.T F.output {historical} {F.new-row} rows-related

history = D.Run.run F.resident historical
expanded = D.Run.run F.resident F.new-row
simulation : T.ProgramR (D.grow false) history expanded
simulation = C.fundamental F.resident {historical} {F.new-row} rows-related

private
  grant-map : ∀ {x y} → D.Change x y → Bool → Bool
  grant-map (D.stay _) bit = bit
  grant-map (D.grow _) bit = not bit

  GrantComparison : ∀ {x y} → D.Change x y → D.Run.Op x → D.Run.Op y → Type
  GrantComparison d (D.Run.query _ (_ , w , _)) (D.Run.query _ (_ , z , _)) = grant-map d w ≡ z
  GrantComparison _ _ _ = Unit

  read-grants : ∀ {x y} {d : D.Change x y} {op op′} → C.Related d op op′ → GrantComparison d op op′
  read-grants {d = D.stay _} (C.at-port _ witness) = fst (snd witness)
  read-grants {d = D.grow _} (C.at-port _ witness) = fst (snd witness)
  read-grants (C.at-path _ _) = tt

  lift-answer : ∀ {x y s c d} (r : C.Related {x} {y} s c d) (u : D.Run.Response x c) →
    isContr (T.AnswerLifts r u)
  lift-answer (C.at-port _ witness) u = D.total-forward (fst witness) u
  lift-answer (C.at-path _ _) tt* = (tt* , tt*) , λ _ → refl

first-grants : D.transfer (D.grow true) (F.offer history) ≡ F.offer expanded
first-grants = read-grants (Head.head-related simulation)

all-historical-runs : (ρ : F.P.Play history) → isContr (T.RightLifts simulation ρ)
all-historical-runs = T.unique-right lift-answer simulation

module Matched (u : D.Ticket D.old-cut) (v : D.Ticket D.new-cut) (match : D.old-result→new u ≡ v) where
  module Old = F.Capture historical u
  module New = F.Capture F.new-row v

  -- The prefix certificate records this particular match, and determines
  -- the related state of both continuations after exactly one answer.
  paired : Head.F.PrefixR 1 simulation Old.prefix New.prefix
  paired = match , tt*
  module After = Head.Runs.After simulation 1 Old.prefix New.prefix paired

  archived : T.ProgramR (D.grow false) Old.resumed New.resumed
  archived = subst2 (T.ProgramR (D.grow false))
    (sym Old.Saved.at-original-cut) (sym New.Saved.at-original-cut) After.residual

  second-grants : D.transfer (D.grow true) (F.offer Old.resumed) ≡ F.offer New.resumed
  second-grants = cong (λ p → D.transfer (D.grow true) (F.offer p)) Old.Saved.at-original-cut
                ∙ read-grants After.pending ∙ sym (cong F.offer New.Saved.at-original-cut)

  remaining-runs : (ρ : F.P.Play Old.resumed) → isContr (T.RightLifts archived ρ)
  remaining-runs = T.unique-right lift-answer archived

-- Even comparing the warrants under the recipient's translation cannot
-- match the pending request in the fresh image to an old parked run.
module AnyIssuer (issue : D.Ticket D.old-cut → Bool)
    (compatible : C.K.El F.issuer D.old-row D.new-row D.rows-related issue (snd F.new-row)) where
  prior : D.M.Env F.Γ
  prior = D.old-row , issue

  -- Even changing the historical issuer cannot forge this request while
  -- preserving the existing promises on inherited replies.
  refuses : (u : D.Ticket D.old-cut) →
    D.transfer (D.grow true) (F.offer (F.Capture.resumed prior u)) ≡ F.offer F.Fresh.resumed → ⊥
  refuses u h = false≢true
    (sym (cong (D.transfer (D.grow true)) (F.Capture.actual-grant prior u)
          ∙ compatible u (D.old-result→new u) refl) ∙ h ∙ F.Fresh.actual-grant)

fresh-refuses : (u : D.Ticket D.old-cut) →
  D.transfer (D.grow true) (F.offer (F.Capture.resumed historical u)) ≡ F.offer F.Fresh.resumed → ⊥
fresh-refuses = AnyIssuer.refuses (snd historical) (snd rows-related)

no-fresh-comparison : (u : D.Ticket D.old-cut) →
  T.ProgramR (D.grow false) (F.Capture.resumed historical u) F.Fresh.resumed → ⊥
no-fresh-comparison u related = fresh-refuses u
  (cong (λ p → D.transfer (D.grow true) (F.offer p)) Old.Saved.at-original-cut
    ∙ read-grants (Head.head-related source) ∙ sym (cong F.offer F.Fresh.Saved.at-original-cut))
  where
  module Old = F.Capture historical u
  source = subst2 (T.ProgramR (D.grow false)) Old.Saved.at-original-cut F.Fresh.Saved.at-original-cut related
