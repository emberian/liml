{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalLookupEcho where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionSyntaxHigherExampleDomain as Echo
import ConversionSyntaxHigher
import ConversionSyntaxHigherGraft as Graft
import ConversionSyntaxHigherArchive as Archive
import ConversionSyntaxReflected as Source
import ConversionSyntaxRelation as Relation
import ConversionSyntaxReplayScan as Scan
import ReflectedParametricGrowth as Growth

open Echo public using (Atom; Edge)

-- One world, one old answer, and one additional answer to the same
-- reflected instrument request. Both receivers run the same Echo code.
ground : Echo.O.Ground ℓ-zero
ground = record { World = Unit ; Ticket = λ _ → Unit ; policy = λ _ q → q
                ; point = λ _ → tt ; edge = λ _ _ _ → refl }
Fresh = λ (_ : Unit) → Unit
module G = Growth.Install.Growth Atom Edge ground Fresh using (R; rel; unique-ticket)
private
  module M = Echo.O.Sem ground using (Env)
  module N = Echo.O.Sem G.R using (Env; val)
  module H = ConversionSyntaxHigher.Over Atom Edge using (Pg; quoteᵒ)
  module HT = ConversionSyntaxHigher.Over.T Atom Edge using (Term; con)
  module HL = ConversionSyntaxHigher.Over.L Atom Edge using (ε)
  module K = Relation.Over.For.K Atom Edge ground G.R G.rel using (envR; Val)
  module V = Relation.Over.For.Old Atom Edge ground G.R G.rel using (resultR)
module R = Relation.Over.For Atom Edge ground G.R G.rel using (bridge; fundamental; at-port; at-path)
module Old = Archive.Over.At Atom Edge ground using (Prompt; launch; result; program; Snapshot)
module New = Archive.Over.At Atom Edge G.R using (Prompt; launch; result; program; Receipt; Snapshot; take; module Snapshot; archive)
module Read = Scan.Source.Growth Atom Edge ground Fresh using (Event; event)

old-row : M.Env Echo.Γ
old-row = (tt* , tt) , tt
new-row : N.Env Echo.Γ
new-row = (tt* , tt) , inl tt
rows : K.envR Echo.Γ old-row new-row
rows = (tt* , refl) , refl

job : HT.Term HL.ε (H.Pg Echo.Γ Echo.now Echo.Echo.output)
job = HT.con (H.quoteᵒ Echo.resident)
old : Old.Prompt
old = Old.launch job old-row
new : New.Prompt
new = New.launch job new-row
abstract
  values : ∀ {x y} → x ≡ y → Old.result old x → New.result new y → Type₀
  values = V.resultR Echo.Echo.output {old-row} {new-row} rows

  private module Rel = Graft.Over.Models.Family.Compared.Rel Atom Edge ground G.R old new R.bridge values using (ProgramR)
  comparison : Rel.ProgramR refl (Old.program old) (New.program new)
  comparison = R.fundamental Echo.resident {old-row} {new-row} rows

receipt : Unit ⊎ Unit → New.Receipt new 1
receipt v = v , tt*
snapshot : Unit ⊎ Unit → New.Snapshot new 1
snapshot v = New.take new 1 (receipt v)
first-new : Read.Event
first-new = Read.event Source.instrument tt tt (N.val Echo.permit new-row) (λ _ → tt) tt

first-new-data : first-new ≡ Read.event Source.instrument tt tt (inl tt) (λ _ → tt) tt
first-new-data = cong (λ warrant → Read.event Source.instrument tt tt warrant (λ _ → tt) tt)
  (sym (K.Val Echo.permit old-row new-row rows))
