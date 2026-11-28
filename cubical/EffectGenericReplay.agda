{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericReplay where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRelationBase as RB
import EffectGenericEnvironment
import EffectGenericHistory
import EffectGenericTelescope
import EffectGenericReassignment

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G : RB.Over.Ground Atom Edge m) where
  module Tel = EffectGenericTelescope.For Atom Edge G using (Telescope; context; lexical)
  module H = EffectGenericHistory.For Atom Edge G using (World; Ticket; Grant; Inventory; received; supplies)
  module Real = RB.Over.Sem Atom Edge G using (Env; execute; module P)
  open H using (World; Ticket)
  open Tel using (context; Telescope)

  module Lexical (F V : World → Type m) (act : (x : World) → F x → V x) where
    L = record G { Ticket = F }
    R = record G { Ticket = V }
    open EffectGenericReassignment.For.Across Atom Edge G F V act using (graph)
    module Env = EffectGenericEnvironment.For.Along Atom Edge G L R graph using (Assign; module Assign)
    assignment : Env.Assign
    Env.Assign.world′ assignment x = x , refl
    Env.Assign.ticket′ assignment p v = subst V p (act _ v) , subst-filler V p (act _ v)
    open EffectGenericEnvironment.For.Along.With Atom Edge G L R graph assignment public using (rebuild)

  module Run (t : Telescope) (δ : Real.Env (context t))
             {x a} (c : RB.Over.S.Cmd Atom Edge (context t) x a)
             (τ : Real.P.Play (Real.execute c δ)) where
    module Source = EffectGenericTelescope.For.WithAnswers Atom Edge G t δ using (inventory; lift-lexical)
    gs : List H.Grant
    gs = H.received (Real.execute c δ) τ
    inventory : H.Inventory
    inventory = Source.inventory gs
    module B = EffectGenericHistory.For.Basis Atom Edge G inventory using (Symbol; ground)
    module Sym = RB.Over.Sem Atom Edge B.ground using (Env; module P)
    abstract
      tag : EffectGenericTelescope.For.Catalogue.Tagged Atom Edge G inventory t δ
      tag = Source.lift-lexical gs
    γ : Sym.Env (context t)
    γ = fst tag
    module Capture = EffectGenericHistory.For.Basis.At Atom Edge G inventory c γ δ (snd tag) using (p; symbolic-execution)

    private
      concrete-basis = Capture.symbolic-execution τ (H.supplies (Tel.lexical t δ) gs)

    -- This one symbolic receipt works for all counterfactual valuations.
    symbols : Sym.P.Play Capture.p
    symbols = fst concrete-basis

    -- A valuation is specified only on these lexical occurrences and the
    -- replies that were actually received. Unused (even empty) fibers in
    -- the target clock impose no section or global-choice assumption.
    module Install (V : World → Type m)
                   (put : (s : EffectGenericHistory.For.Inventory.Slot inventory) → V (fst (EffectGenericHistory.For.Inventory.entry inventory s))) where
      module I = EffectGenericReassignment.For.Instantiate Atom Edge G inventory V put using (apply)
      actual = Lexical.rebuild B.Symbol V I.apply t γ
      δ′ = fst actual
      module P = EffectGenericReassignment.For.Instantiate.At Atom Edge G inventory V put c γ δ δ′ (snd tag) (snd actual) using (Replay; module Replay; module O-run; module N-run)

      certificate : P.Replay τ
      certificate = record
        { symbols = symbols
        ; observed = snd concrete-basis
        ; same-history = P.O-run.writes symbols τ (snd concrete-basis)
        ; counterfactual = P.N-run.replay symbols
        ; predicted-history = λ r → P.N-run.writes symbols (fst r) (snd r)
        }

      -- The contractible comparison includes the actual reply paths. The
      -- target program may also admit other plays, obtained from different
      -- valuations or by answering in a genuinely new part of its fiber.
      unique-run : isContr (P.N-run.T.RightLifts P.N-run.comparison symbols)
      unique-run = P.Replay.counterfactual certificate
