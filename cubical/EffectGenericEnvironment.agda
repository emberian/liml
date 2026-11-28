{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericEnvironment where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRelationBase as RB
import ReflectedRelations
import EffectGenericTelescope

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = RB.Over Atom Edge using (Ground; GroundRel; module Ground; module GroundRel; module Sem)

  module Along (Shape G K : O.Ground m) (B : O.GroundRel G K m) where
    module T = EffectGenericTelescope.For Atom Edge Shape using (Telescope; context; nil; world; flag; grant)
    module L = O.Sem G using (Env; val-key)
    module R = O.Sem K using (Env; val-key)
    module B′ = O.GroundRel B using (WorldR; TicketR)
    module C = ReflectedRelations.Interpret.For Atom Edge G K B using (envR; KeyVal)
    open T

    record Assign : Type m where
      field
        world′ : (x : O.Ground.World G) → Σ[ y ∈ O.Ground.World K ] B′.WorldR x y
        ticket′ : ∀ {x y} (p : B′.WorldR x y) (v : O.Ground.Ticket G x) →
          Σ[ u ∈ O.Ground.Ticket K y ] B′.TicketR p v u

    module With (f : Assign) where
      rebuild : (t : Telescope) (γ : L.Env (context t)) →
        Σ[ δ ∈ R.Env (context t) ] C.envR (context t) γ δ
      rebuild nil γ = tt* , tt*
      rebuild (world t) (γ , x) with rebuild t γ | Assign.world′ f x
      ... | δ , e | y , d = (δ , y) , e , d
      rebuild (flag t) (γ , lift true) with rebuild t γ
      ... | δ , e = (δ , lift true) , e , lift RB.ttR
      rebuild (flag t) (γ , lift false) with rebuild t γ
      ... | δ , e = (δ , lift false) , e , lift RB.ffR
      rebuild (grant t q) (γ , v) with rebuild t γ
      ... | δ , e with Assign.ticket′ f (C.KeyVal q γ δ e) v
      ... | u , d = (δ , u) , e , d
