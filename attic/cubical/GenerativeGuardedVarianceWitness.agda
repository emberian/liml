{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedVarianceWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeGuardedFamily as Source
import GenerativeGuardedVariance as Variance

module Over {ℓ} (sig : Source.Signature) (Operand : Type ℓ) where
  module V = Variance.Over sig Operand
  open V using (module S; Frame; child; endpoints; equation; Residual)
  open Frame using (At; Grant)

  -- A migration of one concrete proof can take advantage of the
  -- existential choices that proof already made. Under a universal
  -- it must still serve *every* new grant, drawing on the actual old
  -- handler's answer for the particular old grant it selects.
  Focus : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) → At x f → Type (ℓ-suc ℓ)
  Focus S.one _ _ _ = Unit*
  Focus (S.same u v) x y _ = endpoints u v x ≡ endpoints u v y
  Focus (S.both a b) x y (h , k) = Focus a x y h × Focus b x y k
  Focus (S.ask m p b) x y (g , h) = Σ[ t ∈ Grant y m p ] Focus b (child x m p g) (child y m p t) h
  Focus (S.each m p b) x y k = (t : Grant y m p) →
    Σ[ g ∈ Grant x m p ] Focus b (child x m p g) (child y m p t) (k g)

  run : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) (h : At x f) → Focus f x y h → At y f
  run S.one _ _ h _ = h
  run (S.same _ _) _ _ h r = subst equation r h
  run (S.both a b) x y (h , k) (r , s) = run a x y h r , run b x y k s
  run (S.ask m p b) x y (g , h) (t , r) = t , run b (child x m p g) (child y m p t) h r
  run (S.each m p b) x y k r t = run b (child x m p g) (child y m p t) (k g) (snd (r t))
    where g = fst (r t)

  focus : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) → Residual f x y →
    (h : At x f) → Focus f x y h
  focus S.one _ _ _ _ = tt*
  focus (S.same _ _) _ _ r _ = r
  focus (S.both a b) x y (r , s) (h , k) = focus a x y r h , focus b x y s k
  focus (S.ask m p b) x y r (g , h) = t , focus b (child x m p g) (child y m p t) (snd (r g)) h
    where t = fst (r g)
  focus (S.each m p b) x y r k t = g , focus b (child x m p g) (child y m p t) (snd (r t)) (k g)
    where g = fst (r t)

  focus-run : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) (r : Residual f x y) (h : At x f) →
    run f x y h (focus f x y r h) ≡ V.run f x y r h
  focus-run S.one _ _ _ _ = refl
  focus-run (S.same _ _) _ _ _ _ = refl
  focus-run (S.both a b) x y (r , s) (h , k) i = focus-run a x y r h i , focus-run b x y s k i
  focus-run (S.ask m p b) x y r (g , h) i = t , focus-run b (child x m p g) (child y m p t) (snd (r g)) h i
    where t = fst (r g)
  focus-run (S.each m p b) x y r k i t = focus-run b (child x m p g) (child y m p t) (snd (r t)) (k g) i
    where g = fst (r t)

  identity : ∀ {Ω} (f : S.Family Operand Ω) (x : Frame Ω) (h : At x f) → Focus f x x h
  identity f x = focus f x x (V.identity f x)

  run-id : ∀ {Ω} (f : S.Family Operand Ω) (x : Frame Ω) (h : At x f) → run f x x h (identity f x h) ≡ h
  run-id f x h = focus-run f x x (V.identity f x) h ∙ V.run-id f x h

  -- The second stage receives exactly the witness produced by the first.
  -- Its choices can therefore vary with that witness, even further down
  -- an alternating sequence of demands and handlers.
  compose : ∀ {Ω} (f : S.Family Operand Ω) (x y z : Frame Ω) (h : At x f) (r : Focus f x y h) →
    Focus f y z (run f x y h r) → Focus f x z h
  compose S.one _ _ _ _ _ _ = tt*
  compose (S.same _ _) _ _ _ _ r s = r ∙ s
  compose (S.both a b) x y z (h , k) (r , t) (s , u) = compose a x y z h r s , compose b x y z k t u
  compose (S.ask m p b) x y z (g , v) (h , r) (k , s) =
    k , compose b (child x m p g) (child y m p h) (child z m p k) v r s
  compose (S.each m p b) x y z v r s k = g ,
    compose b (child x m p g) (child y m p h) (child z m p k) (v g) (snd (r h)) (snd (s k))
    where h = fst (s k)
          g = fst (r h)

  run-compose : ∀ {Ω} (f : S.Family Operand Ω) (x y z : Frame Ω) (h : At x f)
    (r : Focus f x y h) (s : Focus f y z (run f x y h r)) →
    run f x z h (compose f x y z h r s) ≡ run f y z (run f x y h r) s
  run-compose S.one _ _ _ _ _ _ = refl
  run-compose (S.same _ _) _ _ _ h r s = substComposite equation r s h
  run-compose (S.both a b) x y z (h , k) (r , t) (s , u) i =
    run-compose a x y z h r s i , run-compose b x y z k t u i
  run-compose (S.ask m p b) x y z (g , v) (h , r) (k , s) i = k ,
    run-compose b (child x m p g) (child y m p h) (child z m p k) v r s i
  run-compose (S.each m p b) x y z v r s i k =
    run-compose b (child x m p g) (child y m p h) (child z m p k) (v g) (snd (r h)) (snd (s k)) i
    where h = fst (s k)
          g = fst (r h)
