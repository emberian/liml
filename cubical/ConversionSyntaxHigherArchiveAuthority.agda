{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveAuthority where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
import ConversionSyntaxHigherArchiveOffers as O
import ConversionSyntaxHigherExampleAuthority as C
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxHigherExampleContinuation as F

module A = O.A
module Old = O.Chosen C.historical
module New = O.Chosen F.new-row

-- Compare the residuals obtained by evaluating both λ-clients. Their
-- reached cuts are existential, so the comparison includes the cut chart.
RunR : A.Running O.Names → A.Running O.Names → Type
RunR (x , p) (y , q) = Σ[ c ∈ D.Change x y ] C.T.ProgramR c p q

module Matched (u : D.Ticket D.old-cut) (v : D.Ticket D.new-cut) (h : D.old-result→new u ≡ v) where
  module M = C.Matched u v h

  continuations : RunR (Old.opened u) (New.opened v)
  continuations = subst2 RunR (sym (Old.same-machine u)) (sym (New.same-machine v))
                         (D.grow false , M.archived)

  next-warrants : D.transfer (D.grow true) (F.classifyNext (Old.opened u)) ≡ F.classifyNext (New.opened v)
  next-warrants = cong (λ k → D.transfer (D.grow true) (F.classifyNext k)) (Old.same-machine u)
                ∙ M.second-grants ∙ sym (cong F.classifyNext (New.same-machine v))

-- Any candidate comparison must implement the growing chart at these
-- particular cuts. No source archive produces its required second warrant.
private
  Growing : ∀ x y → D.Change x y → Type
  Growing (false , false) (true , false) c = c ≡ D.grow false
  Growing _ _ _ = Unit

  determine : ∀ {x y} (c : D.Change x y) → Growing x y c
  determine (D.stay (false , false)) = tt
  determine (D.stay (false , true)) = tt
  determine (D.stay (true , k)) = tt
  determine (D.grow false) = refl
  determine (D.grow true) = tt

no-earlier-machine : (u : D.Ticket D.old-cut) → RunR (Old.opened u) O.Fresh.opened → ⊥
no-earlier-machine u r = reject (subst2 RunR (Old.same-machine u) O.Fresh.same-machine r)
  where
  reject : RunR (D.old-cut , F.Capture.resumed C.historical u) (D.new-cut , F.Fresh.resumed) → ⊥
  reject (c , residual) = C.no-fresh-comparison u
    (subst (λ s → C.T.ProgramR s (F.Capture.resumed C.historical u) F.Fresh.resumed) (determine c) residual)

module EveryIssuer (issue : D.Ticket D.old-cut → D.Ticket (D.policy D.old-cut D.old-cut))
    (law : C.C.K.El F.issuer D.old-row D.new-row D.rows-related issue (snd F.new-row)) where
  private module I = C.AnyIssuer issue law
  refusal : (u : D.Ticket D.old-cut) →
    D.transfer (D.grow true) (F.classifyNext (O.Chosen.opened I.prior u)) ≡ F.classifyNext O.Fresh.opened → ⊥
  refusal u eq = I.refuses u
    (sym (cong (λ k → D.transfer (D.grow true) (F.classifyNext k)) (O.Chosen.same-machine I.prior u))
      ∙ eq ∙ cong F.classifyNext O.Fresh.same-machine)

-- A warrant may change its type between vats. A chart-respecting method
-- acts on the two reopened programs and their entire residual comparison.
module Warrant {a b} (Prior : A.Running O.Names → Type a) (Later : A.Running O.Names → Type b)
    (carry : ∀ l r → RunR l r → Prior l → Later r)
    (old : (u : D.Ticket D.old-cut) → Prior (Old.opened u)) where

  inherited : (u : D.Ticket D.old-cut) → Later (New.opened (inl u))
  inherited u = carry (Old.opened u) (New.opened (inl u)) (Matched.continuations u (inl u) refl) (old u)

  -- A completed extension remembers its agreement with each transported
  -- proof. This type can retain nontrivial paths when Later is proof-relevant.
  Extension : Type b
  Extension = Σ[ w ∈ ((v : D.Ticket D.new-cut) → Later (New.opened v)) ]
    ((u : D.Ticket D.old-cut) → w (inl u) ≡ inherited u)

  assemble : Later O.Fresh.opened → Extension
  assemble fresh .fst (inl u) = inherited u
  assemble fresh .fst (inr tt) = fresh
  assemble fresh .snd u = refl

  recover : (e : Extension) → assemble (e .fst (inr tt)) ≡ e
  recover (w , agree) i .fst (inl u) = agree u (~ i)
  recover (w , agree) i .fst (inr tt) = w (inr tt)
  recover (w , agree) i .snd u j = agree u (~ i ∨ j)

  missing-warrant : Extension ≃ Later O.Fresh.opened
  missing-warrant = isoToEquiv (iso (λ e → e .fst (inr tt)) assemble (λ _ → refl) recover)
