{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedWindingRealization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as Circle
import ReflectedWinding
open import ReflectedWindingClassification using (Resident; degree; SameAction; complete; realize; module N)

private
  module U = ReflectedWinding.Routes (N.From tt) ReflectedWinding.S.empty tt* using (origin; observe; turns; replay; count-replay)
  -- Seal the execution proof while retaining its equality to the emitted syntax.
  abstract
    with-route : (p : U.origin ≡ U.origin) →
      Σ[ t ∈ Resident ] ((N.route {tt} {tt} t ≡ cong U.observe p) × (t ≡ N.along {tt} {tt} p))
    with-route p = N.along {tt} {tt} p , N.route-along {tt} {tt} p , refl

private
  realized : ℤ → Resident
  realized n = fst (with-route (U.replay n))

  degree-realized : (n : ℤ) → degree (realized n) ≡ n
  degree-realized n =
      cong {x = N.route {tt} {tt} (realized n)} {y = cong U.observe (U.replay n)}
           Circle.winding (fst (snd (with-route (U.replay n))))
    ∙ U.count-replay n

  emitted : (n : ℤ) → realized n ≡ realize n
  emitted n = snd (snd (with-route (U.replay n)))

degree-realize : (n : ℤ) → degree (realize n) ≡ n
degree-realize n = _∙_ {x = degree (realize n)} {y = degree (realized n)} {z = n}
  (sym (cong {x = realized n} {y = realize n} degree (emitted n))) (degree-realized n)

normal-action : (t : Resident) → SameAction t (realize (degree t))
normal-action t = complete t (realize (degree t)) (sym (degree-realize (degree t)))
