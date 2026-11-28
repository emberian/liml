{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt; tt*)
import ResidentProtocol as RP
import InteractionMachine as I
import ProductiveRefoliation as F

module At {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  open RP.Signature S
  open I using (Live; offer; react)
  module Cut = I.Cuts {S = S}

  Shot = Σ World (Live S)

  Event : Shot → Type ℓ
  Event (w , m) = Answer w (offer m)

  step : (x : Shot) → Event x → Shot
  step (w , m) a = next w (offer m) a , react m a

  Prefix : Shot → Type ℓ
  Prefix x = Cut.Prefix (snd x)

  reopen : ∀ {x} → Prefix x → Shot
  reopen h = Cut.cut h , Cut.resume h

  module With (Clock : Shot → Type ℓ) where
    module C = F.ProgramClock Shot Event step Clock
    module P = C.P
    module G = C.G

    -- Attach a finite play of a clock method to an arbitrary subsequent
    -- native prefix. The subsequent answers are already indexed by the
    -- resident selected by every earlier answer, including inside the block.
    prepend : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) →
      Prefix (P.end p ρ) → Prefix x
    prepend (P.ret c) ρ h = h
    prepend (P.call _ k) (a , ρ) h = Cut.event a (prepend (k a) ρ h)

    after-play : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p)
      (h : Prefix (P.end p ρ)) → reopen (prepend p ρ h) ≡ reopen h
    after-play (P.ret c) ρ h = refl
    after-play (P.call _ k) (a , ρ) h = after-play (k a) ρ h

    -- The frontier is a predicate on the original resident's branching
    -- prefixes. An early stop, or a prefix extending past a return, does
    -- not lie on this frontier. No equality test on answers is needed.
    Stops : ∀ {x} → P.Program Clock x → Prefix x → Type ℓ
    Stops (P.ret c) Cut.here = Unit*
    Stops (P.ret c) (Cut.event a h) = Lift ⊥
    Stops (P.call _ k) Cut.here = Lift ⊥
    Stops (P.call _ k) (Cut.event a h) = Stops (k a) h

    Frontier : ∀ {x} → P.Program Clock x → Type ℓ
    Frontier {x} p = Σ (Prefix x) (Stops p)

    branch : ∀ {x} (p : P.Program Clock x) → P.Play p → Frontier p
    branch (P.ret c) ρ = Cut.here , tt*
    branch (P.call _ k) (a , ρ) = Cut.event a (fst (branch (k a) ρ)) , snd (branch (k a) ρ)

    branch-prefix : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) →
      fst (branch p ρ) ≡ prepend p ρ Cut.here
    branch-prefix (P.ret c) ρ = refl
    branch-prefix (P.call _ k) (a , ρ) = cong (Cut.event a) (branch-prefix (k a) ρ)

    branch-end : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) →
      reopen (fst (branch p ρ)) ≡ P.end p ρ
    branch-end p ρ = cong reopen (branch-prefix p ρ) ∙ after-play p ρ Cut.here

    branch-receipt : ∀ {x} (p : P.Program Clock x) → Frontier p → P.Play p
    branch-receipt (P.ret c) (Cut.here , hit) = tt*
    branch-receipt (P.ret c) (Cut.event a h , lift ())
    branch-receipt (P.call _ k) (Cut.here , lift ())
    branch-receipt (P.call _ k) (Cut.event a h , hit) = a , branch-receipt (k a) (h , hit)

    frontier : ∀ {x} (p : P.Program Clock x) → Iso (P.Play p) (Frontier p)
    frontier p = iso (branch p) (branch-receipt p) (restore p) (recover p)
      where
      restore : ∀ {x} (p : P.Program Clock x) (u : Frontier p) →
        branch p (branch-receipt p u) ≡ u
      restore (P.ret c) (Cut.here , hit) = refl
      restore (P.ret c) (Cut.event a h , lift ())
      restore (P.call _ k) (Cut.here , lift ())
      restore (P.call _ k) (Cut.event a h , hit) i =
        let v = restore (k a) (h , hit) i in Cut.event a (fst v) , snd v

      recover : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) →
        branch-receipt p (branch p ρ) ≡ ρ
      recover (P.ret c) ρ = refl
      recover (P.call _ k) (a , ρ) i = a , recover (k a) ρ i

    add-event : ∀ {x} (a : Event x) → G.Session (step x a) → G.Session x
    G.Session.receipt (add-event a t) = a
    G.Session.later (add-event a t) = t

    Section : ∀ {x} → P.Program Clock x → Type ℓ
    Section p = Σ[ ρ ∈ P.Play p ] G.Session (P.end p ρ)

    split : ∀ {x} (p : P.Program Clock x) → G.Session x → Section p
    split p s = C.observe p s , C.suffix p s

    -- Install any new selected future at the endpoint of the chosen
    -- branch. The branch retains all of its microscopic events.
    regraft : ∀ {x} (p : P.Program Clock x) → Section p → G.Session x
    regraft (P.ret c) (ρ , t) = t
    regraft (P.call _ k) ((a , ρ) , t) = add-event a (regraft (k a) (ρ , t))

    sections : ∀ {x} (p : P.Program Clock x) → Iso (G.Session x) (Section p)
    sections p = iso (split p) (regraft p) (recover p) (restore p)
      where
      recover : ∀ {x} (p : P.Program Clock x) (v : Section p) → split p (regraft p v) ≡ v
      recover (P.ret c) (ρ , t) = refl
      recover (P.call _ k) ((a , ρ) , t) i =
        let v = recover (k a) (ρ , t) i in (a , fst v) , snd v

      restore : ∀ {x} (p : P.Program Clock x) (t : G.Session x) → regraft p (split p t) ≡ t
      G.Session.receipt (restore (P.ret c) t i) = G.Session.receipt t
      G.Session.later (restore (P.ret c) t i) = G.Session.later t
      G.Session.receipt (restore (P.call _ k) t i) = G.Session.receipt t
      G.Session.later (restore (P.call _ k) t i) =
        restore (k (G.Session.receipt t)) (G.Session.later t) i

    selected-prefix : ∀ {x} → ℕ → G.Session x → Prefix x
    selected-prefix zero t = Cut.here
    selected-prefix (suc n) t = Cut.event (G.Session.receipt t)
      (selected-prefix n (G.Session.later t))

    -- Count a play in front of an already measured suffix. This also
    -- counts adaptively chosen block lengths without a global bound.
    ticks : ∀ {x} (p : P.Program Clock x) → P.Play p → ℕ → ℕ
    ticks (P.ret c) ρ n = n
    ticks (P.call _ k) (a , ρ) n = suc (ticks (k a) ρ n)

    selected-prepend : ∀ {x} (p : P.Program Clock x) (t : G.Session x) n →
      prepend p (C.observe p t) (selected-prefix n (C.suffix p t)) ≡
      selected-prefix (ticks p (C.observe p t) n) t
    selected-prepend (P.ret c) t n = refl
    selected-prepend (P.call _ k) t n =
      cong (Cut.event (G.Session.receipt t)) (selected-prepend
        (k (G.Session.receipt t)) (G.Session.later t) n)

    -- Prefix and reopened screenshot are a dependent pair. Paths of this
    -- type remember which actual input sequence led to the resident.
    Capture : Shot → Type ℓ
    Capture x = Σ[ h ∈ Prefix x ] (Live S (Cut.cut h))

    captured : ∀ {x} → Prefix x → Capture x
    captured h = h , Cut.resume h

    module By (decide : (x : Shot) → Clock x → (a : Event x) →
                 P.Program Clock (step x a)) where
      module B = C.By decide
      Position = B.Position

      Menu : Position → Type ℓ
      Menu (x , c) = (a : Event x) → P.Program Clock (step x a)

      method : (z : Position) → Menu z → P.Program Clock (fst z)
      method z menu = P.call tt menu

      chart : RP.Signature ℓ ℓ ℓ
      RP.Signature.World chart = Position
      RP.Signature.Command chart = Menu
      RP.Signature.Answer chart z menu = P.Play (method z menu)
      RP.Signature.next chart z menu ρ = P.end (method z menu) ρ , P.value (method z menu) ρ

      -- A resident offers every possible continuation of this clock turn.
      -- Reacting to one complete play reopens the chart at its chosen cut.
      schedule : (z : Position) → Live chart z
      offer (schedule (x , c)) = decide x c
      react (schedule z) ρ = schedule (B.move z ρ)

      module Outer = I.Cuts {S = chart}
      Blocks : Position → Type ℓ
      Blocks z = Outer.Prefix (schedule z)

      upstream : ∀ {z} → Blocks z → Prefix (fst z)
      upstream Outer.here = Cut.here
      upstream {z} (Outer.event ρ h) = prepend (B.turn z) ρ (upstream h)

      boundary : ∀ {z} (h : Blocks z) → reopen (upstream h) ≡ fst (Outer.cut h)
      boundary Outer.here = refl
      boundary {z} (Outer.event ρ h) =
        after-play (B.turn z) ρ (upstream h) ∙ boundary h

      chart-resume : ∀ {z} (h : Blocks z) → Outer.resume h ≡ schedule (Outer.cut h)
      chart-resume Outer.here = refl
      chart-resume (Outer.event ρ h) = chart-resume h

      selected-paths : (z : Position) → G.Session (fst z) ≃ B.B.Session z
      selected-paths = B.session-equivalence

      block-prefix : ∀ {z} → ℕ → B.B.Session z → Blocks z
      block-prefix zero t = Outer.here
      block-prefix (suc n) t = Outer.event (B.B.Session.receipt t)
        (block-prefix n (B.B.Session.later t))

      elapsed : ∀ {z} → Blocks z → ℕ
      elapsed Outer.here = zero
      elapsed {z} (Outer.event ρ h) = ticks (B.turn z) ρ (elapsed h)

      -- Exactly n macrosteps consume this many microscopic events *on
      -- this branch*. Equality is of native prefixes, before projection
      -- to an endpoint or a view.
      group-prefix : ∀ {z} n (s : G.Session (fst z)) →
        let h = block-prefix n (B.group (snd z) s) in
        upstream h ≡ selected-prefix (elapsed h) s
      group-prefix zero s = refl
      group-prefix {z} (suc n) s =
        cong (prepend (B.turn z) ρ) (group-prefix {z = B.move z ρ} n tail)
        ∙ selected-prepend (B.turn z) s (elapsed (block-prefix n (B.group (snd (B.move z ρ)) tail)))
        where
        ρ = C.observe (B.turn z) s
        tail = C.suffix (B.turn z) s

      flatten-prefix : ∀ {z} n (t : B.B.Session z) →
        let h = block-prefix n t in upstream h ≡ selected-prefix (elapsed h) (B.flatten t)
      flatten-prefix {z} n t = subst
        (λ u → upstream (block-prefix n u) ≡ selected-prefix (elapsed (block-prefix n u)) (B.flatten t))
        (secEq (selected-paths z) t) (group-prefix {z = z} n (B.flatten t))

      -- Inside a retained block the original answers remain observable.
      -- The number of microscopic events inspected need not be a boundary.
      regroup-at-source : ∀ {z} n (s : G.Session (fst z)) →
        captured (selected-prefix n (B.flatten (B.group (snd z) s))) ≡
        captured (selected-prefix n s)
      regroup-at-source {z} n s = cong (λ u → captured (selected-prefix n u))
        (retEq (selected-paths z) s)

      regroup-at-chart : ∀ {z} n (t : B.B.Session z) →
        captured (upstream (block-prefix n (B.group (snd z) (B.flatten t)))) ≡
        captured (upstream (block-prefix n t))
      regroup-at-chart {z} n t = cong (λ u → captured (upstream (block-prefix n u)))
        (secEq (selected-paths z) t)
