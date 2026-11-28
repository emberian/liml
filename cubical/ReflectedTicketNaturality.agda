{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedTicketNaturality where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedRelationBase as B
import ReflectedRelations

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  module I = ReflectedRelations.Interpret Atom Edge
  open O.S

  module Source where
    -- The term can use the entire pure grammar and all its equations.
    -- Only its external interface consists of two fixed, named ports.
    Resident : Atom → Atom → Type ℓ
    Resident a b = Tm empty (piT (reply (atom a)) (pull (reply (atom b)) drop))

    Body : (a : Atom) → Key empty → Type ℓ
    Body a q = Tm (empty ▻ reply (atom a)) (pull (reply q) drop)

    carry : {a : Atom} {q : Key empty} → atom a ≡ q → Body a q
    carry {a} p = subst (Body a) p var

    -- A conversion actually present in the source is itself executable.
    along : ∀ {a b} → atom {empty} a ≡ atom b → Resident a b
    along p = lam (carry p)


  module At {m} (clock : O.Ground m) where
    open Source public
    open O.Ground clock using (World; point; policy)

    Family = World → Type m
    withTickets : Family → O.Ground m
    withTickets F = record clock { Ticket = F }

    module Map (F H : Family) (f : (x : World) → F x → H x) where
      graph : O.GroundRel (withTickets F) (withTickets H) m
      graph = record
        { WorldR = _≡_
        ; TicketR = λ {x} p u v → PathP (λ i → H (p i)) (f x u) v
        ; policyR = λ p q i → policy (p i) (q i)
        ; pointR = λ _ → refl
        ; edgeR = λ a b z i → refl
        }
      module J = I.For (withTickets F) (withTickets H) graph

      -- In an open environment the address itself is computed. The square
      -- ranges over the address path produced by the interpretation of q.
      contextual : ∀ {Γ} (q k : Key Γ) (t : Tm Γ (piT (reply q) (pull (reply k) drop)))
        (γ : J.Left.Env Γ) (δ : J.Right.Env Γ) (e : J.envR Γ γ δ)
        (u : F (J.Left.val-key q γ)) (v : H (J.Right.val-key q δ))
        → PathP (λ i → H (J.KeyVal q γ δ e i)) (f _ u) v
        → PathP (λ i → H (J.KeyVal k γ δ e i))
                (f _ (J.Left.val t γ u)) (J.Right.val t δ v)
      contextual q k t γ δ e = J.Val t γ δ e

    run : ∀ {a b} → Resident a b → (F : Family) → F (point a) → F (point b)
    run t F = O.Sem.val (withTickets F) t tt*

    natural : ∀ {a b} (t : Resident a b) (F H : Family)
      (f : (x : World) → F x → H x) (u : F (point a))
      → f (point b) (run t F u) ≡ run t H (f (point a) u)
    natural {a} {b} t F H f u =
      Map.contextual F H f (atom a) (atom b) t tt* tt* tt* u (f _ u) refl

    From : Atom → Family
    From a x = point a ≡ x

    route : ∀ {a b} → Resident a b → point a ≡ point b
    route {a} t = run t (From a) refl

    -- Yoneda's argument inside the actual reflected interpreter: transport
    -- of u evaluates the universal path ticket. Naturality then determines
    -- the resident on every other family, including families with holonomy.
    represents : ∀ {a b} (t : Resident a b) (F : Family) (u : F (point a))
      → subst F (route t) u ≡ run t F u
    represents {a} t F u =
      natural t (From a) F (λ _ p → subst F p u) refl
      ∙ cong (run t F) (substRefl {B = F} u)

    path-at-id : ∀ {x y : World} (p : x ≡ y) → subst (x ≡_) p refl ≡ p
    path-at-id {x} = J (λ _ p → subst (x ≡_) p refl ≡ p) (substRefl {B = x ≡_} refl)

    route-unique : ∀ {a b} (t : Resident a b) (p : point a ≡ point b)
      → ((F : Family) (u : F (point a)) → subst F p u ≡ run t F u)
      → p ≡ route t
    route-unique {a} t p acts = sym (path-at-id p) ∙ acts (From a) refl

    same-route : ∀ {a b} (t s : Resident a b)
      → ((F : Family) (u : F (point a)) → run t F u ≡ run s F u)
      → route t ≡ route s
    same-route {a} t s agrees = agrees (From a) refl

    same-action : ∀ {a b} (t s : Resident a b) → route t ≡ route s
      → (F : Family) (u : F (point a)) → run t F u ≡ run s F u
    same-action t s h F u =
      sym (represents t F u) ∙ cong (λ p → subst F p u) h ∙ represents s F u

    read-key : (F : Family) → Key empty → World
    read-key F q = O.Sem.val-key (withTickets F) q tt*

    private
      carry-action : ∀ {a} (F : Family) (u : F (point a))
        {q : Key empty} (p : atom a ≡ q)
        → O.Sem.val (withTickets F) (carry p) (tt* , u)
          ≡ subst F (cong (read-key F) p) u
      carry-action {a} F u p = sym
        (fromPathP {A = λ i → F (read-key F (p i))}
          (λ i → O.Sem.val (withTickets F)
                   (subst-filler (Body a) p var i) (tt* , u)))

    along-action : ∀ {a b} (F : Family) (u : F (point a)) (p : atom {empty} a ≡ atom b)
      → run (along p) F u ≡ subst F (cong (read-key F) p) u
    along-action F u p = carry-action F u p

    route-along : ∀ {a b} (p : atom {empty} a ≡ atom b)
      → route {a} {b} (along {a} {b} p) ≡ cong (read-key (From a)) p
    route-along {a} {b} p =
      _∙_
          {x = route {a} {b} (along {a} {b} p)}
          {y = subst (From a) (cong (read-key (From a)) p) refl}
          {z = cong (read-key (From a)) p}
          (carry-action {a} (From a) refl {q = atom b} p)
          (path-at-id {x = point a} {y = point b} (cong (read-key (From a)) p))
