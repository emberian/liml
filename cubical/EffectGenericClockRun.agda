{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericClockRun where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; map; _∷_)
import ReflectedRelationBase as RB
import EffectGenericClock
import EffectGenericClockScope
import EffectGenericTelescope
import EffectGenericHistory
import EffectGenericReassignment

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G K : RB.Over.Ground Atom Edge m) where
  module H = EffectGenericHistory.For Atom Edge G using (module S; module Real; Inventory; Grant; received; module Basis)
  module D = EffectGenericReassignment.For.Journal Atom Edge K (RB.Over.Ground.Ticket K)
                using (Row; record-run; module M)
  module Scope = EffectGenericClockScope.For Atom Edge G K using (Chart)
  module Tel = EffectGenericTelescope.For Atom Edge G using (Telescope; context)

  module Run (t : Tel.Telescope) (δ : H.Real.Env (Tel.context t)) {x a}
             (c : H.S.Cmd (Tel.context t) x a) (τ : H.Real.P.Play (H.Real.execute c δ)) where
    module Old = EffectGenericTelescope.For.WithAnswers Atom Edge G t δ using (inventory; lift-lexical)
    module Capture = EffectGenericTelescope.For.WithAnswers.Execution.Replay Atom Edge G t δ c τ using (replay)
    grants : List H.Grant
    grants = H.received (H.Real.execute c δ) τ
    inventory : H.Inventory
    inventory = Old.inventory grants
    module B = H.Basis inventory using (ground; Symbol; module Sym)
    module L = EffectGenericReassignment.For.Journal Atom Edge B.ground B.Symbol using (record-run)
    module Actual = EffectGenericReassignment.For.Journal Atom Edge G (RB.Over.Ground.Ticket G) using (record-run)
    module Projection = EffectGenericReassignment.For.Across Atom Edge G B.Symbol (RB.Over.Ground.Ticket G)
                           (H.Basis.read inventory) using (row; module At; module L)

    private
      same-log : ∀ {A : H.Real.P.World → Type m} {w} (p : B.Sym.P.Program A w) (ρ : B.Sym.P.Play p) →
        L.record-run p ρ ≡ Projection.L.record-run p ρ
      same-log (B.Sym.P.ret v) _ = refl
      same-log {w = w} (B.Sym.P.call (q , a , r) k) (v , ρ) =
        cong ((w , q , a , v) ∷_) (same-log (k v) ρ)

    abstract
      γ : B.Sym.Env (Tel.context t)
      γ = fst (Old.lift-lexical grants)

      symbols : B.Sym.P.Play (B.Sym.execute c γ)
      symbols = fst Capture.replay

      source-journal : map Projection.row (L.record-run (B.Sym.execute c γ) symbols) ≡
                       Actual.record-run (H.Real.execute c δ) τ
      source-journal = cong (map Projection.row) (same-log (B.Sym.execute c γ) symbols) ∙
                       Projection.At.writes c {γ} {δ} (snd (Old.lift-lexical grants)) symbols τ (snd Capture.replay)

    module Input (f : Scope.Chart) where
      module Space = EffectGenericClockScope.For.Assignment Atom Edge G K f inventory using (Slots)
      module Supply (put : Space.Slots) where
        module Ch = EffectGenericClockScope.For.At Atom Edge G K f inventory put using (chart; rebuild; module Move)
        abstract
          target : D.M.Env (Tel.context t)
          target = fst (Ch.rebuild t γ)

          bound : EffectGenericClock.For.Move.Rel.Core.envR Atom Edge B.ground K Ch.chart (Tel.context t) γ target
          bound = snd (Ch.rebuild t γ)

        module J = EffectGenericClock.For.Move.At Atom Edge B.ground K Ch.chart c {γ} {target} bound using (replay; writes)

        -- The input need only populate the lexical grants and the actual
        -- replies of τ. The result is an execution at the changed clock
        -- with its ordered list of warrants and replies reconciled.
        run : Σ[ υ ∈ D.M.P.Play (D.M.execute c target) ]
                map Ch.Move.push-row (L.record-run (B.Sym.execute c γ) symbols) ≡
                D.record-run (D.M.execute c target) υ
        run = fst witness , J.writes symbols (fst witness) (snd witness)
          where witness = fst (J.replay symbols)
