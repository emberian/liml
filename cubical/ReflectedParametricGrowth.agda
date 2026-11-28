{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedParametricGrowth where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit)
open import Cubical.Functions.Embedding using (isEmbedding→hasPropFibers)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; _+_; _-_)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (isEmbedding-inl)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as Circle
import ReflectedRelationBase
import ReflectedCommandRelations
import FirstUnmatchedReply
import ReflectedEcho
import ReflectedProgram
import ReflectedWinding

module Install {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = ReflectedRelationBase.Over Atom Edge
  module S = O.S

  module Growth {m : Level} (L : O.Ground m)
      (Fresh : O.Ground.World L → Type m) where
    module G = O.Ground L

    Grown : G.World → Type m
    Grown x = G.Ticket x ⊎ Fresh x

    R : O.Ground m
    O.Ground.World R = G.World
    O.Ground.Ticket R = Grown
    O.Ground.policy R = G.policy
    O.Ground.point R = G.point
    O.Ground.edge R = G.edge

    -- Evidence retains the whole chosen clock path, including its monodromy.
    TicketOver : ∀ {x y} → x ≡ y → G.Ticket x → Grown y → Type m
    TicketOver p a b = PathP (λ i → Grown (p i)) (inl a) b

    rel : O.GroundRel L R m
    O.GroundRel.WorldR rel = _≡_
    O.GroundRel.TicketR rel = TicketOver
    O.GroundRel.policyR rel p q i = G.policy (p i) (q i)
    O.GroundRel.pointR rel _ = refl
    O.GroundRel.edgeR rel _ _ _ i = refl

    unique-ticket : ∀ {x y} (p : x ≡ y) (a : G.Ticket x) →
      isContr (Σ[ b ∈ Grown y ] TicketOver p a b)
    unique-ticket p a = isContrSinglP (λ i → Grown (p i)) (inl a)

    carry-old : ∀ {x y} (p : x ≡ y) (a : G.Ticket x) →
      subst Grown p (inl a) ≡ inl (subst G.Ticket p a)
    carry-old p a = fromPathP {A = λ i → Grown (p i)}
      (λ i → inl (subst-filler G.Ticket p a i))

    carry-fresh : ∀ {x y} (p : x ≡ y) (b : Fresh x) →
      subst Grown p (inr b) ≡ inr (subst Fresh p b)
    carry-fresh p b = fromPathP {A = λ i → Grown (p i)}
      (λ i → inr (subst-filler Fresh p b i))

    private
      side : ∀ {x} → Grown x → Bool
      side (inl _) = false
      side (inr _) = true

    fresh-has-no-predecessor : ∀ {x y} (p : x ≡ y) (a : G.Ticket x) (b : Fresh y) →
      TicketOver p a (inr b) → ⊥
    fresh-has-no-predecessor p a b h = false≢true (λ i → side {p i} (h i))

    -- The converse question has an exact answer even for higher ticket
    -- spaces. Path induction reduces the old tag to a fiber of the inclusion.
    unique-old-source : ∀ {x y} (p : x ≡ y) (b : G.Ticket y) →
      isContr (Σ[ a ∈ G.Ticket x ] TicketOver p a (inl b))
    unique-old-source {x} = J
      (λ y p → (b : G.Ticket y) → isContr (Σ[ a ∈ G.Ticket x ] TicketOver p a (inl b)))
      (λ b → (b , refl) , isEmbedding→hasPropFibers isEmbedding-inl (inl b) (b , refl))

    module Rel = ReflectedCommandRelations.Interpret.For Atom Edge L R rel
    module Core = Rel.Core
    module Left = O.Sem L
    module Right = O.Sem R

    same-boolean : ∀ {Γ} (t : S.Tm Γ (S.bool Γ)) {γ δ} →
      Core.envR Γ γ δ → lower (Left.val t γ) ≡ lower (Right.val t δ)
    same-boolean t {γ} {δ} e = ReflectedRelationBase.sameBit (lower (Core.Val t γ δ e))

    module Runs {Γ x a} (c : S.Cmd Γ x a) {γ δ} (e : Core.envR Γ γ δ) where
      module T = Rel.Trace a {γ} {δ} e
      module Coverage = FirstUnmatchedReply.Analysis Left.signature Right.signature Rel.bridge
        {A = λ w → Left.El a (γ , w)} {D = λ w → Right.El a (δ , w)}
        (Rel.resultR a {γ} {δ} e)
      comparison = Rel.executeR c {γ} {δ} e

      -- Related plays carry their intermediate cuts, reply evidence, and
      -- dependent return value. Uniqueness includes those choices of evidence.
      replay : (ρ : Left.P.Play (Left.execute c γ)) → isContr (T.RightLifts comparison ρ)
      replay = T.unique-right (λ o v → unique-ticket (fst o) v) comparison

      source : Coverage.DecideSources
      source o (inl v) = inl (unique-old-source (fst o) v)
      source o (inr b) = inr (λ { (v , h) → fresh-has-no-predecessor (fst o) v b h })

      classify : (τ : Right.P.Play (Right.execute c δ)) →
        isContr (Coverage.LeftLifts comparison τ) ⊎ Coverage.FirstUnmatched comparison τ
      classify = Coverage.classify source comparison

      -- A universal claim at the new fiber has exactly two cases. The
      -- second handler receives the first unanswered obligation on this
      -- specific run, following its actual sequence of request cuts.
      cover : ∀ {u} (Q : Right.P.Play (Right.execute c δ) → Type u) →
        ((ρ : Left.P.Play (Left.execute c γ)) (τ : Right.P.Play (Right.execute c δ)) →
          T.PlayR comparison ρ τ → Q τ) →
        ((τ : Right.P.Play (Right.execute c δ)) → Coverage.FirstUnmatched comparison τ → Q τ) →
        (τ : Right.P.Play (Right.execute c δ)) → Q τ
      cover = Coverage.cover-grown source comparison

    replayed-boolean : ∀ {Γ x} (c : S.Cmd Γ x (S.bool (S.names Γ))) {γ δ}
      (e : Core.envR Γ γ δ) (ρ : Left.P.Play (Left.execute c γ)) →
      lower (Left.P.value (Left.execute c γ) ρ) ≡
      lower (Right.P.value (Right.execute c δ) (fst (fst (Runs.replay c {γ} {δ} e ρ))))
    replayed-boolean c {γ} {δ} e ρ =
      ReflectedRelationBase.sameBit (lower (K.T.valueR {d = K.comparison} {ρ = ρ} {τ = τ} h))
      where
      module K = Runs c {γ} {δ} e
      τ = fst (fst (K.replay ρ))
      h = snd (fst (K.replay ρ))

-- Both summands are genuine clock-dependent covers. The old channel
-- increments on a turn, while the fresh one follows an independently
-- specified cover. Here that cover deliberately runs the opposite way.
module Clock where
  module I = Install Unit (λ _ _ → Unit)
  module O = I.O
  module C = ReflectedProgram.ClockReceipt
  module W = ReflectedWinding.Closed

  Old : O.Ground ℓ-zero
  O.Ground.World Old = Circle.S¹
  O.Ground.Ticket Old = Circle.helix
  O.Ground.policy Old _ q = q
  O.Ground.point Old _ = Circle.base
  O.Ground.edge Old _ _ _ = Circle.loop

  reverse-clock : Circle.S¹ → Circle.S¹
  reverse-clock Circle.base = Circle.base
  reverse-clock (Circle.loop i) = Circle.loop (~ i)

  module E = I.Growth Old (λ s → Circle.helix (reverse-clock s))

  old-winding : (n z : ℤ) →
    subst E.Grown (cong W.observe (W.replay n)) (inl z) ≡ inl (z + n)
  old-winding n z = E.carry-old (cong W.observe (W.replay n)) z
                  ∙ cong inl (W.carry-replay n z)

  reverse-intLoop : (n : ℤ) → cong reverse-clock (Circle.intLoop n) ≡ Circle.intLoop (- n)
  reverse-intLoop (pos zero) = refl
  reverse-intLoop (pos (suc zero)) =
    cong-∙ reverse-clock refl Circle.loop ∙ sym (lUnit (sym Circle.loop))
  reverse-intLoop (pos (suc (suc n))) =
    cong-∙ reverse-clock (Circle.intLoop (pos (suc n))) Circle.loop
    ∙ cong (_∙ sym Circle.loop) (reverse-intLoop (pos (suc n)))
  reverse-intLoop (negsuc zero) = lUnit Circle.loop
  reverse-intLoop (negsuc (suc n)) =
    cong-∙ reverse-clock (Circle.intLoop (negsuc n)) (sym Circle.loop)
    ∙ cong (_∙ Circle.loop) (reverse-intLoop (negsuc n))

  fresh-winding : (n z : ℤ) →
    subst E.Grown (cong W.observe (W.replay n)) (inr z) ≡ inr (z - n)
  fresh-winding n z = E.carry-fresh (cong W.observe (W.replay n)) z
    ∙ cong inr
        (cong (λ p → subst Circle.helix p z)
          (cong (cong reverse-clock) (W.recover (Circle.intLoop n))
           ∙ reverse-intLoop n ∙ sym (W.recover (Circle.intLoop (- n))))
         ∙ W.carry-replay (- n) z)

  module Echo = ReflectedEcho.Over.Resident Unit (λ _ _ → Unit) C.clock C.clock C.permit

  module Live (warrant : ℤ) where
    old-env : E.Left.Env C.Γ
    old-env = tt* , warrant

    grown-env : E.Right.Env C.Γ
    grown-env = tt* , inl warrant

    env-evidence : E.Core.envR C.Γ old-env grown-env
    env-evidence = tt* , refl

    module OldEcho = Echo.At Old old-env
    module GrownEcho = Echo.At E.R grown-env
    module K = E.Runs Echo.echo {old-env} {grown-env} env-evidence

    fresh-run-has-no-source : (z : ℤ) (ρ : E.Left.P.Play OldEcho.program) →
      K.T.PlayR K.comparison ρ (GrownEcho.run (inr z)) → ⊥
    fresh-run-has-no-source z (v , _) h = E.fresh-has-no-predecessor {x = Circle.base} refl v z (fst h)

    -- The actual continuation returns the ticket at its final cut. Both
    -- winding numbers below are visible by reading the resulting value.
    old-result-after-turn : (n z : ℤ) →
      E.Right.P.value GrownEcho.program
        (GrownEcho.run (subst E.Grown (cong W.observe (W.replay n)) (inl z))) ≡ inl (z + n)
    old-result-after-turn n z = GrownEcho.value-is-answer _ ∙ old-winding n z

    fresh-result-after-turn : (n z : ℤ) →
      E.Right.P.value GrownEcho.program
        (GrownEcho.run (subst E.Grown (cong W.observe (W.replay n)) (inr z))) ≡ inr (z - n)
    fresh-result-after-turn n z = GrownEcho.value-is-answer _ ∙ fresh-winding n z
