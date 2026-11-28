{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericClockScope where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import ReflectedRelationBase as RB
import EffectGenericClock
import EffectGenericEnvironment
import EffectGenericHistory

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G K : RB.Over.Ground Atom Edge m) where
  module O = RB.Over Atom Edge using (module S; module Ground)
  module G = O.Ground G
  module K = O.Ground K
  module H = EffectGenericHistory.For Atom Edge G using (Inventory; module Inventory; module Basis)

  -- This map changes the chart without supplying any tickets on it.
  record Chart : Type (ℓ-max ℓ m) where
    field
      clock : G.World → K.World
      policy : (x q : G.World) → clock (G.policy x q) ≡ K.policy (clock x) (clock q)
      point : (a : Atom) → clock (G.point a) ≡ K.point a
      edge : ∀ a b (e : Edge a b) →
             PathP (λ i → clock (G.edge a b e i) ≡ K.edge a b e i) (point a) (point b)

  module Assignment (f : Chart) (I : H.Inventory) where
    open Chart f
    module B = H.Basis I using (Symbol)

    -- Giving target tickets at the inventory's occurrences completely
    -- specifies a map out of its symbolic ticket family, up to paths.
    Slots = (s : H.Inventory.Slot I) → K.Ticket (clock (fst (H.Inventory.entry I s)))
    Actions = (x : G.World) → B.Symbol x → K.Ticket (clock x)

    extend : Slots → Actions
    extend η x (s , p) = subst K.Ticket (cong clock p) (η s)

    restrict : Actions → Slots
    restrict g s = g _ (s , refl)

    assignment-space : Slots ≃ Actions
    assignment-space = isoToEquiv (iso extend restrict recover
      (λ η i s → substRefl {B = K.Ticket} (η s) i))
      where
      recover : (g : Actions) → extend (restrict g) ≡ g
      recover g i x (s , p) = J (λ y q → extend (restrict g) y (s , q) ≡ g y (s , q))
                                (substRefl {B = K.Ticket} (g _ (s , refl))) p i

  module At (f : Chart) (I : H.Inventory) (put : Assignment.Slots f I) where
    open Chart f
    module B = H.Basis I using (ground; Symbol)
    module C = EffectGenericClock.For Atom Edge B.ground K using (ClockMap)
    assign : (x : G.World) → B.Symbol x → K.Ticket (clock x)
    assign = Assignment.extend f I put

    chart : C.ClockMap
    chart = record { clock = clock ; at-policy = policy ; at-name = point ; along-edge = edge ; send = assign }
    module Move = EffectGenericClock.For.Move Atom Edge B.ground K chart using (graph; push-row)

    module Env = EffectGenericEnvironment.For.Along Atom Edge G B.ground K Move.graph using (Assign; module Assign; module With)
    bindings : Env.Assign
    Env.Assign.world′ bindings x = clock x , refl
    Env.Assign.ticket′ bindings {x} p v = subst K.Ticket p (assign x v) , subst-filler K.Ticket p (assign x v)
    open Env.With bindings public using (rebuild)
