{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationParser where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_; invEq; retEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-cong-equiv-fst; Σ≡Prop; fiberProjEquiv)
open import Cubical.Functions.Embedding using (hasPropFibers→isEmbedding)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit*; tt; tt*)
import InteractionFoliationClock as LiveClock
import ResidentProtocol as RP

module At {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module L = LiveClock.At S
  open L using (Shot; Event; step; Prefix; module Cut)

  module With (Clock : Shot → Type ℓ) where
    module F = L.With Clock
    module P = F.P

    -- Empty is a proper prefix precisely when there is another request.
    -- A return leaves no partial block; it begins the next turn instead.
    Inside : ∀ {x} → P.Program Clock x → Type ℓ
    Inside (P.ret c) = Lift ⊥
    Inside {x} (P.call _ k) = Unit* {ℓ = ℓ} ⊎ (Σ[ a ∈ Event x ] Inside (k a))

    inputs : ∀ {x} (p : P.Program Clock x) → Inside p → Prefix x
    inputs (P.ret c) (lift ())
    inputs (P.call _ k) (inl _) = Cut.here
    inputs (P.call _ k) (inr (a , r)) = Cut.event a (inputs (k a) r)

    -- Keep the executable remainder when editing inside a turn. Its next
    -- event is answered by the resident at the actual current source cut.
    remaining : ∀ {x} (p : P.Program Clock x) (r : Inside p) →
      P.Program Clock (L.reopen (inputs p r))
    remaining (P.ret _) (lift ())
    remaining (P.call _ k) (inl _) = P.call tt k
    remaining (P.call _ k) (inr (a , r)) = remaining (k a) r

    finish : ∀ {x} (p : P.Program Clock x) (r : Inside p) →
      P.Play (remaining p r) → P.Play p
    finish (P.ret _) (lift ())
    finish (P.call _ k) (inl _) ρ = ρ
    finish (P.call _ k) (inr (a , r)) ρ = a , finish (k a) r ρ

    finish-position : ∀ {x} (p : P.Program Clock x) (r : Inside p)
      (ρ : P.Play (remaining p r)) → Path (Σ Shot Clock)
        (P.end p (finish p r ρ) , P.value p (finish p r ρ))
        (P.end (remaining p r) ρ , P.value (remaining p r) ρ)
    finish-position (P.ret _) (lift ())
    finish-position (P.call _ k) (inl _) ρ = refl
    finish-position (P.call _ k) (inr (a , r)) ρ = finish-position (k a) r ρ

    finish-prefix : ∀ {x} (p : P.Program Clock x) (r : Inside p)
      (ρ : P.Play (remaining p r)) →
      F.prepend p (finish p r ρ) Cut.here ≡
      Cut.append (inputs p r) (F.prepend (remaining p r) ρ Cut.here)
    finish-prefix (P.ret _) (lift ())
    finish-prefix (P.call _ k) (inl _) ρ = refl
    finish-prefix (P.call _ k) (inr (a , r)) ρ = cong (Cut.event a) (finish-prefix (k a) r ρ)

    module By (decide : (x : Shot) → Clock x → (a : Event x) →
                 P.Program Clock (step x a)) where
      module M = F.By decide
      module B = M.B
      open M using (Position; Blocks; upstream; module Outer)

      data Parsed (z : Position) : Type ℓ where
        pause : Inside (B.turn z) → Parsed z
        complete : (ρ : B.Block z) → Parsed (B.move z ρ) → Parsed z

      render : ∀ {z} → Parsed z → Prefix (fst z)
      render {z} (pause u) = inputs (B.turn z) u
      render {z} (complete ρ rest) = F.prepend (B.turn z) ρ (render rest)

      Scan : ∀ {x} → P.Program Clock x → Type ℓ
      Scan p = Inside p ⊎ (Σ[ ρ ∈ P.Play p ] Parsed (P.end p ρ , P.value p ρ))

      -- An answer is pushed across a partial block or into the receipt
      -- of a completed block, depending on the outcome of the recursive scan.
      extend : ∀ x (k : (a : Event x) → P.Program Clock (step x a)) (a : Event x) →
        Scan (k a) → Scan (P.call {x = x} tt k)
      extend x k a (inl r) = inl (inr (a , r))
      extend x k a (inr (ρ , rest)) = inr ((a , ρ) , rest)

      start : ∀ z (a : Event (fst z)) → Scan (decide (fst z) (snd z) a) → Parsed z
      start z a (inl r) = pause (inr (a , r))
      start z a (inr (ρ , rest)) = complete (a , ρ) rest

      -- A new turn consumes its first event before scanning its method.
      -- Thus passing unconsumed input from a return into the next turn
      -- always makes progress around the mutual recursion.
      mutual
        parse : (z : Position) → Prefix (fst z) → Parsed z
        parse z Cut.here = pause (inl tt*)
        parse z (Cut.event a h) = start z a (scan (decide (fst z) (snd z) a) h)

        scan : ∀ {x} (p : P.Program Clock x) → Prefix x → Scan p
        scan {x} (P.ret c) h = inr (tt* , parse (x , c) h)
        scan (P.call _ k) Cut.here = inl (inl tt*)
        scan {x} (P.call _ k) (Cut.event a h) = extend x k a (scan (k a) h)

      unscan : ∀ {x} (p : P.Program Clock x) → Scan p → Prefix x
      unscan p (inl r) = inputs p r
      unscan p (inr (ρ , rest)) = F.prepend p ρ (render rest)

      unscan-extend : ∀ x (k : (a : Event x) → P.Program Clock (step x a))
        (a : Event x) (v : Scan (k a)) →
        unscan (P.call {x = x} tt k) (extend x k a v) ≡ Cut.event a (unscan (k a) v)
      unscan-extend x k a (inl r) = refl
      unscan-extend x k a (inr u) = refl

      render-start : ∀ z a (v : Scan (decide (fst z) (snd z) a)) →
        render (start z a v) ≡ Cut.event a (unscan (decide (fst z) (snd z) a) v)
      render-start z a (inl r) = refl
      render-start z a (inr u) = refl

      mutual
        render-parse : ∀ z h → render (parse z h) ≡ h
        render-parse z Cut.here = refl
        render-parse z (Cut.event a h) = render-start z a (scan p h) ∙
          cong (Cut.event a) (unscan-scan p h)
          where p = decide (fst z) (snd z) a

        unscan-scan : ∀ {x} (p : P.Program Clock x) h → unscan p (scan p h) ≡ h
        unscan-scan {x} (P.ret c) h = render-parse (x , c) h
        unscan-scan (P.call _ k) Cut.here = refl
        unscan-scan {x} (P.call _ k) (Cut.event a h) = unscan-extend x k a (scan (k a) h) ∙
          cong (Cut.event a) (unscan-scan (k a) h)

      scan-inside : ∀ {x} (p : P.Program Clock x) (r : Inside p) →
        scan p (inputs p r) ≡ inl r
      scan-inside (P.ret c) (lift ())
      scan-inside (P.call _ k) (inl _) = refl
      scan-inside {x} (P.call _ k) (inr (a , r)) = cong (extend x k a) (scan-inside (k a) r)

      scan-past : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) (h : Prefix (P.end p ρ)) →
        scan p (F.prepend p ρ h) ≡ inr (ρ , parse (P.end p ρ , P.value p ρ) h)
      scan-past (P.ret c) ρ h = refl
      scan-past {x} (P.call _ k) (a , ρ) h = cong (extend x k a) (scan-past (k a) ρ h)

      parse-render : ∀ {z} (d : Parsed z) → parse z (render d) ≡ d
      parse-render (pause (inl _)) = refl
      parse-render {z} (pause (inr (a , r))) =
        cong (start z a) (scan-inside (decide (fst z) (snd z) a) r)
      parse-render {z} (complete (a , ρ) d) =
        cong (start z a) (scan-past (decide (fst z) (snd z) a) ρ (render d))
        ∙ cong (complete (a , ρ)) (parse-render d)

      classification : ∀ z → Iso (Prefix (fst z)) (Parsed z)
      classification z = iso (parse z) render parse-render (render-parse z)

      -- Reopen the pending clock code after an arbitrary fine history.
      -- At a completed block the native screenshot path carries its code
      -- from the archived successor to the replayed original resident.
      pending : ∀ {z} (d : Parsed z) → P.Program Clock (L.reopen (render d))
      pending {z} (pause r) = remaining (B.turn z) r
      pending {z} (complete ρ d) = subst (P.Program Clock)
        (sym (F.after-play (B.turn z) ρ (render d))) (pending d)

      reopen-clock : ∀ z (h : Prefix (fst z)) → P.Program Clock (L.reopen h)
      reopen-clock z h = subst (P.Program Clock) (cong L.reopen (render-parse z h))
        (pending (parse z h))

      -- Stopping at the start of a fresh turn is visible in the chart.
      -- A nonempty unfinished turn represents an interior editing point.
      Boundary : ∀ {z} → Parsed z → Type ℓ
      Boundary (pause (inl _)) = Unit*
      Boundary (pause (inr _)) = Lift ⊥
      Boundary (complete ρ d) = Boundary d

      boundary-prop : ∀ {z} (d : Parsed z) → isProp (Boundary d)
      boundary-prop (pause (inl _)) b c = refl
      boundary-prop (pause (inr _)) (lift ())
      boundary-prop (complete ρ d) = boundary-prop d

      boundary? : ∀ {z} (d : Parsed z) → Dec (Boundary d)
      boundary? (pause (inl _)) = yes tt*
      boundary? (pause (inr _)) = no (λ { (lift ()) })
      boundary? (complete ρ d) = boundary? d

      whole : ∀ {z} → Blocks z → Parsed z
      whole Outer.here = pause (inl tt*)
      whole (Outer.event ρ h) = complete ρ (whole h)

      at-boundary : ∀ {z} (h : Blocks z) → Boundary (whole h)
      at-boundary Outer.here = tt*
      at-boundary (Outer.event ρ h) = at-boundary h

      close : ∀ {z} (d : Parsed z) → Boundary d → Blocks z
      close (pause (inl _)) b = Outer.here
      close (pause (inr _)) (lift ())
      close (complete ρ d) b = Outer.event ρ (close d b)

      whole-blocks : ∀ z → Iso (Blocks z) (Σ (Parsed z) Boundary)
      whole-blocks z = iso (λ h → whole h , at-boundary h) (λ (d , b) → close d b)
        (λ (d , b) → Σ≡Prop boundary-prop (restore d b)) recover
        where
        restore : ∀ {z} (d : Parsed z) (b : Boundary d) → whole (close d b) ≡ d
        restore (pause (inl _)) b = refl
        restore (pause (inr _)) (lift ())
        restore (complete ρ d) b = cong (complete ρ) (restore d b)

        recover : ∀ {z} (h : Blocks z) → close (whole h) (at-boundary h) ≡ h
        recover Outer.here = refl
        recover (Outer.event ρ h) = cong (Outer.event ρ) (recover h)

      render-whole : ∀ {z} (b : Blocks z) → render (whole b) ≡ upstream b
      render-whole Outer.here = refl
      render-whole {z} (Outer.event ρ b) = cong (F.prepend (B.turn z) ρ) (render-whole b)

      parse-upstream : ∀ {z} (b : Blocks z) → parse z (upstream b) ≡ whole b
      parse-upstream {z} b = cong (parse z) (sym (render-whole b)) ∙ parse-render (whole b)

      -- Classify the actual homotopy fiber, including paths in higher input
      -- data and paths equating the replay of the proposed chart prefix to h.
      lifts : ∀ z (h : Prefix (fst z)) → fiber (upstream {z}) h ≃ Boundary (parse z h)
      lifts z h =
        Σ-cong-equiv-snd (λ b → congEquiv (isoToEquiv (classification z))
          ∙ₑ pathToEquiv (cong (λ d → d ≡ parse z h) (parse-upstream b)))
        ∙ₑ Σ-cong-equiv-fst {B = λ d → fst d ≡ parse z h} (isoToEquiv (whole-blocks z))
        ∙ₑ invEquiv (fiberProjEquiv (Parsed z) Boundary (parse z h))

      unique-lift : ∀ z (h : Prefix (fst z)) → isProp (fiber (upstream {z}) h)
      unique-lift z h u v = sym (retEq e u)
        ∙ cong (invEq e) (boundary-prop (parse z h) (fst e u) (fst e v)) ∙ retEq e v
        where e = lifts z h

      lift? : ∀ z (h : Prefix (fst z)) → Dec (fiber (upstream {z}) h)
      lift? z h with boundary? (parse z h)
      ... | yes b = yes (invEq (lifts z h) b)
      ... | no n = no (λ v → n (fst (lifts z h) v))

      -- Source equality between two completed block histories lifts with
      -- all its higher structure, without assuming their inputs form a set.
      boundary-paths : ∀ z (u v : Blocks z) → (u ≡ v) ≃ (upstream u ≡ upstream v)
      boundary-paths z u v = cong upstream , hasPropFibers→isEmbedding (unique-lift z) u v
