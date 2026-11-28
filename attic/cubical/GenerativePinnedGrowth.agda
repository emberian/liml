{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePinnedGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaSyntax as L
import TwoPort as Ports
open import GenerativePinnedClock

Side = Lift {j = ℓ-suc ℓ-zero} Bool

wide-cut : I.Context Γ
wide-cut = I.context Side (λ _ → env Ports.standard)

SourceClock = Side → Clock
arity = L.key L.⊗ L.ticket
module Wide = X.N.At {a = arity} wide-cut (λ _ → A origin)

route : SourceClock → I.Map U wide-cut
route f = I.map L.idS (λ _ → origin) (λ w i → env (f w i))

wide : SourceClock → Source.Normal → Wide.Normal
wide f = X.N.Substitution.normal-substitute (route f) A

load : SourceClock → Wide.Normal
load f = wide f (Source.normalize raw)

-- Project the very same normalized package to a singleton historical cut.
-- This is the concrete projection used in PinnedWarrantGrowth.
project : Bool → Wide.Normal → Loaded.Normal
project b (code , witness) = code , λ _ → witness (lift b)

-- Establish the restriction law with an arbitrary saved body. The
-- normalizer can remain abstract inside the projection proof.
project-resume : (n : Source.Normal) (f : SourceClock) (b : Bool) →
  project b (wide f n) ≡ Run.normal (f (lift b)) n
project-resume n f b = refl

abstract
  at-case : (f g : SourceClock) (b : Bool) →
    load f ≡ load g → saved (f (lift b)) ≡ saved (g (lift b))
  at-case f g b e = sym (project-resume (Source.normalize raw) f b)
    ∙ cong (project b) e ∙ project-resume (Source.normalize raw) g b

vary : SourceClock
vary (lift false) = refl
vary (lift true) = Ports.swap

still : SourceClock
still _ = refl

-- The old cut saw only false. Both runs were stationary at that world.
Recorded = project false (load vary) ≡ project false (load still)

abstract
  agree-at : (n : Source.Normal) (f g : SourceClock) (b : Bool) →
    f (lift b) ≡ g (lift b) → project b (wide f n) ≡ project b (wide g n)
  agree-at n f g b eq = project-resume n f b ∙ cong (λ c → Run.normal c n) eq
    ∙ sym (project-resume n g b)

old-comparison : Recorded
old-comparison = agree-at (Source.normalize raw) vary still false refl

abstract
  differs-at : (f g : SourceClock) (b : Bool) →
    f (lift b) ≡ Ports.swap → g (lift b) ≡ refl → load f ≡ load g → ⊥
  differs-at f g b l r e = saved-separates
    (sym (cong saved l) ∙ at-case f g b e ∙ cong saved r)

no-new-comparison : load vary ≡ load still → ⊥
no-new-comparison = differs-at vary still true refl refl

replay : load vary ≡ load still → Recorded
replay = cong (project false)

-- The new world has no historical origin. Its port swap rules out an
-- extension of the very comparison stored at the old cut.
new-world : fiber (λ (_ : Unit* {ℓ-suc ℓ-zero}) → lift {j = ℓ-suc ℓ-zero} false) (lift true) → ⊥
new-world (h , p) = false≢true (cong lower p)

no-extension : fiber replay old-comparison → ⊥
no-extension (e , agrees) = no-new-comparison e
