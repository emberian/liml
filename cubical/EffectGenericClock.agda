{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.List.Base using (_∷_; map)
import EffectGenericReassignment
import ReflectedCommandRelations
import ReflectedRelationBase

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G K : ReflectedRelationBase.Over.Ground Atom Edge m) where
  module O = ReflectedRelationBase.Over Atom Edge
  module S = O.S
  module G = O.Ground G
  module K = O.Ground K
  module L = EffectGenericReassignment.For.Journal Atom Edge G G.Ticket
  module D = EffectGenericReassignment.For.Journal Atom Edge K K.Ticket

  record ClockMap : Type (ℓ-max ℓ m) where
    field
      clock : G.World → K.World
      at-policy : (x q : G.World) → clock (G.policy x q) ≡ K.policy (clock x) (clock q)
      at-name : (a : Atom) → clock (G.point a) ≡ K.point a
      along-edge : (a b : Atom) (e : Edge a b) →
        PathP (λ i → clock (G.edge a b e i) ≡ K.edge a b e i) (at-name a) (at-name b)
      send : (x : G.World) → G.Ticket x → K.Ticket (clock x)

  module Move (f : ClockMap) where
    open ClockMap f

    graph : O.GroundRel G K m
    graph = record
      { WorldR = λ x y → clock x ≡ y
      ; TicketR = λ {x} p v u → PathP (λ i → K.Ticket (p i)) (send x v) u
      ; policyR = λ {x} {_} {q} u v → at-policy x q ∙ cong₂ K.policy u v
      ; pointR = at-name
      ; edgeR = along-edge
      }

    module Rel = ReflectedCommandRelations.Interpret.For Atom Edge G K graph

    push-row : L.Row → D.Row
    push-row (x , q , w , v) =
      clock x , clock q , subst K.Ticket (at-policy x q) (send (G.policy x q) w) , send q v

    -- A warrant first crosses the chart's policy comparison, then the
    -- comparison to this particular request in the destination vat.
    private
      after-policy : ∀ {x y z} (p : x ≡ y) (q : y ≡ z) {w : K.Ticket x} {v : K.Ticket z} →
        PathP (λ i → K.Ticket ((p ∙ q) i)) w v →
        PathP (λ i → K.Ticket (q i)) (subst K.Ticket p w) v
      after-policy p q {w} h = toPathP (sym (substComposite K.Ticket p q w) ∙ fromPathP h)

    module Theater {A : G.World → Type m} {B : K.World → Type m}
                   (V : ∀ {x y} → clock x ≡ y → A x → B y → Type m) where
      module T = Rel.Obs.Lifted Rel.bridge V

      journal : ∀ {x y s p q} (h : T.ProgramR {x} {y} s p q)
                {ρ : L.M.P.Play p} {τ : D.M.P.Play q} → T.PlayR h ρ τ →
                map push-row (L.record-run p ρ) ≡ D.record-run q τ
      journal (T.retR _) _ = refl
      journal {x} {s = cut} (T.callR {c = (key , w , route)} o k)
              {v , ρ} {u , τ} (t , rel) i =
        (cut i , fst o i , carried i , t i) ∷ journal (k v u t) {ρ} {τ} rel i
        where
        carried = after-policy (at-policy x key) (cong₂ K.policy cut (fst o)) (fst (snd o))

    module At {Γ x a} (c : S.Cmd Γ x a) {γ : L.M.Env Γ} {δ : D.M.Env Γ}
              (e : Rel.Core.envR Γ γ δ) where
      module J = Theater (Rel.resultR a {γ} {δ} e)
      comparison = Rel.executeR c {γ} {δ} e
      left = L.M.execute c γ
      right = D.M.execute c δ

      replay : (ρ : L.M.P.Play left) → isContr (J.T.RightLifts comparison ρ)
      replay = J.T.unique-right (λ o v → isContrSinglP (λ i → K.Ticket (fst o i)) (send _ v)) comparison

      writes : (ρ : L.M.P.Play left) (τ : D.M.P.Play right) → J.T.PlayR comparison ρ τ →
               map push-row (L.record-run left ρ) ≡ D.record-run right τ
      writes ρ τ = J.journal comparison {ρ} {τ}
