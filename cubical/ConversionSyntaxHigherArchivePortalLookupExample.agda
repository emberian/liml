{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalLookupExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionSyntaxHigherArchivePortal as Portal
import ConversionSyntaxHigherArchivePortalLookup as Lookup
import ConversionSyntaxHigherGraft as Graft
open import ConversionSyntaxHigherArchivePortalLookupEcho
  using (Atom; Edge; ground; Fresh; module G; module R; old; new; values; comparison;
         module Old; module New; module Read; receipt; snapshot; first-new)

-- One captured reply, with absolute offsets counted from seven.
module Q = Lookup.Over.Growth.Compared.At Atom Edge ground Fresh old new values comparison 1 7
  using (refuse; impossible; Refusal; lookup)
private
  module Pair = Portal.Over.Models.Family.Compared.At Atom Edge ground G.R old new R.bridge values comparison 1
    using (Warrant; module Warrant)
  module Match = Graft.Over.Models.Family.Compared.At Atom Edge ground G.R old new R.bridge values comparison 1
    using (Graft)

offer : Pair.Warrant
Pair.Warrant.answers offer (R.at-port tag h) v = G.unique-ticket (fst h) v
Pair.Warrant.answers offer (R.at-path _ _) _ = (tt* , tt*) , λ _ → refl

private
  module P = Portal.Over.Models.Family.Compared.At.Forward Atom Edge ground G.R old new R.bridge values comparison 1
    (Pair.Warrant.answers offer) using (record-new; afterᵒ)
  module PT = Portal.Over.Models.Family.Compared.At.Forward.T Atom Edge ground G.R old new R.bridge values comparison 1
    (Pair.Warrant.answers offer) using (con)

module Lang = Lookup.Over.Growth.Compared.At.Install.Lang Atom Edge ground Fresh old new values comparison 1 7 offer
  using (Input; DetailSort; eval; dispatch; original; explain; module T; module L; module Code; module Eval)
open Lang.L using (ε; top; pop; _⇒_)
open Lang.T using (Term; lam; app; var)
open Lang using (Input; DetailSort)

recorded : Unit ⊎ Unit → Term ε Input
recorded v = Lang.Code.term (P.record-new (receipt v))

-- The lookup chooses between two caller-supplied archives. At the same
-- call site, changing only the recorded reply changes which argument wins.
choose : Term ε (Input ⇒ Input ⇒ Input ⇒ Input)
choose = lam (Lang.dispatch (var top)
  (lam (lam (lam (var (pop top)))))
  (lam (lam (lam (var top)))))

select : Unit ⊎ Unit → Term ε Input → Term ε Input → Term ε Input
select v x y = app (app (app choose (recorded v)) x) y

accepted-choice : (x y : Term ε Input) → Lang.eval (select (inl tt) x y) ≡ Lang.eval x
accepted-choice x y = refl
refused-choice : (x y : Term ε Input) → Lang.eval (select (inr tt) x y) ≡ Lang.eval y
refused-choice x y = refl

private
  fresh? : Unit ⊎ Unit → Bool
  fresh? (inl _) = false
  fresh? (inr _) = true

  pick : Unit ⊎ Unit → Term ε Input
  pick v = select v (recorded (inl tt)) (recorded (inr tt))

different-branches : pick (inl tt) Lang.T.≈ pick (inr tt) → ⊥
different-branches h = false≢true (cong (λ x → fresh? (fst (New.Snapshot.prefix (lower (lower x)))))
  (Lang.Eval.invariant h tt*))

-- On acceptance the client opens the certified receiver. On refusal the
-- client recovers the receiving machine directly from the retained event.
retain : Term ε (Input ⇒ Input)
retain = lam (Lang.dispatch (var top) (Lang.Code.term (PT.con P.afterᵒ)) Lang.original)

retains : (v : Unit ⊎ Unit) → lower (lower (Lang.eval (app retain (recorded v)))) ≡ snapshot v
retains (inl _) = refl
retains (inr _) = refl

-- Supply the default for an inherited receipt as the second argument.
-- A new answer returns the first failure's offset and full instrument event.
diagnose : Term ε (Input ⇒ DetailSort ⇒ DetailSort)
diagnose = lam (lam (Lang.dispatch (var (pop top)) (lam (var (pop top))) Lang.explain))

reports : (fallback : ℕ × Read.Event) →
  lower (Lang.eval (app diagnose (recorded (inr tt))) (lift fallback)) ≡ (7 , first-new)
reports fallback = refl

inherited-keeps-default : (fallback : ℕ × Read.Event) →
  lower (Lang.eval (app diagnose (recorded (inl tt))) (lift fallback)) ≡ fallback
inherited-keeps-default fallback = refl

rejection : Q.Refusal
rejection = Q.refuse (snapshot (inr tt)) 7 first-new refl

refused-receipt : Q.lookup (snapshot (inr tt)) ≡ inr rejection
refused-receipt = refl

no-old-snapshot : (a : Old.Snapshot old 1) → Match.Graft a (snapshot (inr tt)) → ⊥
no-old-snapshot = Q.impossible rejection
