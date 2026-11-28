{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationCompose where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import InteractionFoliationClock
import ProductiveClockHandler
import ProductiveRefoliation

module For {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module H = InteractionFoliationClock.At S
  open H using (Shot; Event; step; Prefix; reopen)

  -- A result is deposited at the resident reopened by its *actual prefix*.
  Report : (Shot → Type ℓ) → Shot → Type ℓ
  Report A x = Σ[ h ∈ Prefix x ] A (reopen h)

  push : ∀ {A x} (a : Event x) → Report A (step x a) → Report A x
  push a (h , v) = H.Cut.event a h , v

  module First (Clock₁ : Shot → Type ℓ) where
    module L = ProductiveClockHandler.Install Shot Event step Clock₁
    module C = L.C
    module P = L.P
    module G = L.G

    native : ∀ {A x} (p : P.Program A x) → P.Play p → Report A x
    native (P.ret v) ρ = H.Cut.here , v
    native {A} (P.call _ k) (a , ρ) = push {A} a (native (k a) ρ)

    front : ∀ {A x} (p : P.Program Clock₁ x) (ρ : P.Play p) →
      Report A (P.end p ρ) → Report A x
    front (P.ret c) ρ u = u
    front {A} (P.call _ k) (a , ρ) u = push {A} a (front {A} (k a) ρ u)

    -- The callback receives the complete dependent play of the first method.
    module Listen {A : Shot → Type ℓ} where
      Parts : ∀ {x} (p : P.Program Clock₁ x)
        (k : (ρ : P.Play p) → P.Program A (P.end p ρ)) → Type ℓ
      Parts p k = Σ[ ρ ∈ P.Play p ] P.Play (k ρ)

      pack : ∀ {x} (p : P.Program Clock₁ x) k → Parts p k → P.Play (L.listen p k)
      pack (P.ret c) k (ρ , σ) = σ
      pack (P.call _ f) k ((a , ρ) , σ) = a , pack (f a) (λ τ → k (a , τ)) (ρ , σ)

      unpack : ∀ {x} (p : P.Program Clock₁ x) k → P.Play (L.listen p k) → Parts p k
      unpack (P.ret c) k σ = tt* , σ
      unpack (P.call _ f) k (a , σ) =
        let (ρ , τ) = unpack (f a) (λ υ → k (a , υ)) σ in (a , ρ) , τ

      pack-unpack : ∀ {x} (p : P.Program Clock₁ x) k (u : P.Play (L.listen p k)) →
        pack p k (unpack p k u) ≡ u
      pack-unpack (P.ret c) k u = refl
      pack-unpack (P.call _ f) k (a , u) i = a , pack-unpack (f a) (λ ρ → k (a , ρ)) u i

      unpack-pack : ∀ {x} (p : P.Program Clock₁ x) k (u : Parts p k) →
        unpack p k (pack p k u) ≡ u
      unpack-pack (P.ret c) k (ρ , σ) = refl
      unpack-pack (P.call _ f) k ((a , ρ) , σ) i =
        let (τ , υ) = unpack-pack (f a) (λ v → k (a , v)) (ρ , σ) i in (a , τ) , υ

      plays : ∀ {x} (p : P.Program Clock₁ x) k → Parts p k ≃ P.Play (L.listen p k)
      plays p k = isoToEquiv (iso (pack p k) (unpack p k) (pack-unpack p k) (unpack-pack p k))

      receipt : ∀ {x} (p : P.Program Clock₁ x) k (ρ : P.Play p) (σ : P.Play (k ρ)) →
        native (L.listen p k) (pack p k (ρ , σ)) ≡ front {A} p ρ (native (k ρ) σ)
      receipt (P.ret c) k ρ σ = refl
      receipt (P.call _ f) k (a , ρ) σ =
        cong (push {A} a) (receipt (f a) (λ τ → k (a , τ)) ρ σ)

    module By (pick₁ : (x : Shot) → Clock₁ x → (a : Event x) → P.Program Clock₁ (step x a)) where
      module F = C.By pick₁

      module Over (Clock₂ : F.Position → Type ℓ) where
        Joint : Shot → Type ℓ
        Joint x = Σ[ c ∈ Clock₁ x ] Clock₂ (x , c)
        module J = ProductiveRefoliation.ProgramClock Shot Event step Joint
        module O = ProductiveRefoliation.ProgramClock F.Position F.Block F.move Clock₂
        module Q = O.P
        module K = Listen {Joint}

        lower : ∀ {z} → Q.Program Clock₂ z → P.Program Joint (fst z)
        lower {z} (Q.ret d) = P.ret (snd z , d)
        lower {z} (Q.call _ k) = L.listen (F.turn z) (λ ρ → lower (k ρ))

        lower-plays : ∀ {z} (p : Q.Program Clock₂ z) → Q.Play p ≃ P.Play (lower p)
        lower-plays (Q.ret d) = idEquiv _
        lower-plays {z} (Q.call _ k) = Σ-cong-equiv-snd (λ ρ → lower-plays (k ρ))
          ∙ₑ K.plays (F.turn z) (λ ρ → lower (k ρ))

        expanded : ∀ {z} (p : Q.Program Clock₂ z) → Q.Play p → Report Joint (fst z)
        expanded {z} (Q.ret d) π = H.Cut.here , snd z , d
        expanded {z} (Q.call _ k) (ρ , π) = front {Joint} (F.turn z) ρ (expanded (k ρ) π)

        -- This path compares every microscopic answer and transports both
        -- final clock states along the path of resumed residents.
        adequate : ∀ {z} (p : Q.Program Clock₂ z) (π : Q.Play p) →
          native (lower p) (lower-plays p .fst π) ≡ expanded p π
        adequate (Q.ret d) π = refl
        adequate {z} (Q.call _ k) (ρ , π) =
          K.receipt (F.turn z) (λ τ → lower (k τ)) ρ (lower-plays (k ρ) .fst π)
          ∙ cong (front {Joint} (F.turn z) ρ) (adequate (k ρ) π)

        private
          watch-listen : ∀ {x} (p : P.Program Clock₁ x)
            (k : (ρ : P.Play p) → P.Program Joint (P.end p ρ)) (s : G.Session x) →
            J.observe (L.listen p k) s ≡ K.pack p k
              (C.observe p s , J.observe (k (C.observe p s)) (C.suffix p s))
          watch-listen (P.ret c) k s = refl
          watch-listen (P.call _ f) k s i =
            let a = G.Session.receipt s
            in a , watch-listen (f a) (λ ρ → k (a , ρ)) (G.Session.later s) i

        -- The equivalence of plays takes the branch actually selected by
        -- nested observation to the branch actually selected by native code.
        observes : ∀ {z} (p : Q.Program Clock₂ z) (s : G.Session (fst z)) →
          J.observe (lower p) s ≡ lower-plays p .fst (O.observe p (F.group (snd z) s))
        observes (Q.ret d) s = refl
        observes {z} (Q.call _ k) s =
          let p = F.turn z ; ρ = C.observe p s
          in watch-listen p (λ τ → lower (k τ)) s
             ∙ cong (λ π → K.pack p (λ τ → lower (k τ)) (ρ , π))
                 (observes (k ρ) (C.suffix p s))

        actual-receipt : ∀ {z} (p : Q.Program Clock₂ z) (s : G.Session (fst z)) →
          native (lower p) (J.observe (lower p) s) ≡ expanded p (O.observe p (F.group (snd z) s))
        actual-receipt {z} p s = cong (native (lower p)) (observes p s)
          ∙ adequate p (O.observe p (F.group (snd z) s))

        Runtime = Σ[ z ∈ Σ Shot Joint ] G.Session (fst z)

        direct : ∀ {x} (p : P.Program Joint x) → G.Session x → Runtime
        direct p s = let ρ = J.observe p s in (P.end p ρ , P.value p ρ) , J.suffix p s

        nested : ∀ {z} (p : Q.Program Clock₂ z) → F.B.Session z → Runtime
        nested p t =
          let π = O.observe p t ; z′ = Q.end p π
          in (fst z′ , snd z′ , Q.value p π) , F.flatten (O.suffix p t)

        private
          finish-listen : ∀ {x} (p : P.Program Clock₁ x)
            (k : (ρ : P.Play p) → P.Program Joint (P.end p ρ)) (s : G.Session x) →
            direct (L.listen p k) s ≡ direct (k (C.observe p s)) (C.suffix p s)
          finish-listen (P.ret c) k s = refl
          finish-listen (P.call _ f) k s = let a = G.Session.receipt s
            in finish-listen (f a) (λ ρ → k (a , ρ)) (G.Session.later s)

        -- Equality here also preserves the entire unconsumed native session.
        residual : ∀ {z} (p : Q.Program Clock₂ z) (s : G.Session (fst z)) →
          direct (lower p) s ≡ nested p (F.group (snd z) s)
        residual {z} (Q.ret d) s =
          cong (λ u → (fst z , snd z , d) , u) (sym (retEq (F.session-equivalence z) s))
        residual {z} (Q.call _ k) s =
          let p = F.turn z ; ρ = C.observe p s
          in finish-listen p (λ τ → lower (k τ)) s ∙ residual (k ρ) (C.suffix p s)

        module By₂ (pick₂ : (z : F.Position) → Clock₂ z → (ρ : F.Block z) →
                      Q.Program Clock₂ (F.move z ρ)) where
          module B = O.By pick₂

          decide : (x : Shot) → Joint x → (a : Event x) → P.Program Joint (step x a)
          decide x (c , d) a =
            L.listen (pick₁ x c a) (λ ρ → lower (pick₂ (x , c) d (a , ρ)))

          module Flat = J.By decide

          join : B.Position → Flat.Position
          join ((x , c) , d) = x , c , d

          turn-compiled : (v : B.Position) → Flat.turn (join v) ≡ lower (B.turn v)
          turn-compiled ((x , c) , d) = refl

          -- The outer driver consumes a real first-clock session. At every
          -- round the compiled driver consumes the corresponding microscopic
          -- session. Both keep their own selected next clock state.
          NestedRuntime = Σ[ v ∈ B.Position ] F.B.Session (fst v)

          unpack-runtime : NestedRuntime → Runtime
          unpack-runtime (v , t) = join v , F.flatten t

          flat-step : Runtime → Runtime
          flat-step (z , s) = direct (Flat.turn z) s

          nested-step : NestedRuntime → NestedRuntime
          nested-step (v , t) = B.move v (O.observe (B.turn v) t) , O.suffix (B.turn v) t

          step-commutes : (r : NestedRuntime) →
            flat-step (unpack-runtime r) ≡ unpack-runtime (nested-step r)
          step-commutes (v , t) =
            residual (B.turn v) (F.flatten t)
            ∙ cong (nested (B.turn v)) (secEq (F.session-equivalence (fst v)) t)

          iterate : ∀ {a} {A : Type a} → ℕ → (A → A) → A → A
          iterate zero f r = r
          iterate (suc n) f r = iterate n f (f r)

          rounds : (n : ℕ) (r : NestedRuntime) →
            iterate n flat-step (unpack-runtime r) ≡ unpack-runtime (iterate n nested-step r)
          rounds zero r = refl
          rounds (suc n) r = cong (iterate n flat-step) (step-commutes r)
            ∙ rounds n (nested-step r)

          -- On full sessions the forward map successively reopens the
          -- selected futures, then runs the installed native clock. The
          -- following receipt and tick equations identify its actual action
          -- at each boundary, including those reached later in the session.
          sessions : (v : B.Position) → B.B.Session v ≃ Flat.B.Session (join v)
          sessions v = invEquiv (B.session-equivalence v)
            ∙ₑ invEquiv (F.session-equivalence (fst v))
            ∙ₑ Flat.session-equivalence (join v)

          head-commutes : (v : B.Position) (t : B.B.Session v) →
            Flat.B.Session.receipt (sessions v .fst t)
            ≡ lower-plays (B.turn v) .fst (B.B.Session.receipt t)
          head-commutes v t =
            observes (B.turn v) (F.flatten (B.flatten t))
            ∙ cong (λ u → lower-plays (B.turn v) .fst (O.observe (B.turn v) u))
                (secEq (F.session-equivalence (fst v)) (B.flatten t))
            ∙ cong (λ u → lower-plays (B.turn v) .fst (B.B.Session.receipt u))
                (secEq (B.session-equivalence v) t)

          OuterImage = Σ B.Position B.B.Session
          FlatImage = Σ Flat.Position Flat.B.Session

          outer-tick : OuterImage → OuterImage
          outer-tick (v , t) = B.move v (B.B.Session.receipt t) , B.B.Session.later t

          flat-tick : FlatImage → FlatImage
          flat-tick (z , t) = Flat.move z (Flat.B.Session.receipt t) , Flat.B.Session.later t

          refoliate : OuterImage → FlatImage
          refoliate (v , t) = join v , sessions v .fst t

          private
            strip : OuterImage → NestedRuntime
            strip (v , t) = v , B.flatten t

            image : Runtime → FlatImage
            image (z , s) = z , Flat.group (snd z) s

            strip-tick : (w : OuterImage) → nested-step (strip w) ≡ strip (outer-tick w)
            strip-tick (v , t) =
              let p = B.turn v ; s = B.flatten t ; v′ = B.move v (O.observe p s)
              in cong (λ u → v′ , u) (sym (retEq (B.session-equivalence v′) (O.suffix p s)))
                 ∙ cong (λ u → strip (outer-tick (v , u))) (secEq (B.session-equivalence v) t)

          tick-commutes : (w : OuterImage) →
            flat-tick (refoliate w) ≡ refoliate (outer-tick w)
          tick-commutes w = cong image (step-commutes (strip w))
            ∙ cong (λ r → image (unpack-runtime r)) (strip-tick w)
