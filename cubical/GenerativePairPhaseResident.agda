{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairPhaseResident where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Unit.Base using (Unit; tt*)
open import Cubical.HITs.S1.Base using (S¹; base)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeEmbedding as Emb
import GenerativePairChart as Pair
import GenerativePairPhase as Phase
import ReflectedCalculus

private
  module E = Emb.Model Bool Unit (λ k _ → Phase.Evidence k) using (module D; module I; El; worlds)
  module Q = Pair.Chart.Over Phase.T Phase.A Phase.B using (target)
  complete = G.snoc Q.target Phase.C
  env = E.I.env (E.worlds complete)

-- Every family in the generative frame grammar can inspect key and ticket
-- values. Here the issue is the actual higher witness authorizing a ticket.
-- Varying that witness keeps the entire erased environment fixed.
indistinguishable : (z : S¹) → Path (E.D.Env _) (env (Phase.with-phase z)) (env (Phase.with-phase base))
indistinguishable z = refl

private
  represented : ∀ {a} (C : G.Ty _ a) (t : L.Term _ a) (z : S¹) → Type
  represented C t z = E.El C (env (Phase.with-phase z)) (E.D.eval t (env (Phase.with-phase z)))

-- Even allowing a comparison only on this one fiber, a generative type
-- evaluated at any written term cannot present the phase-path predicate.
unrepresentable : ∀ {a} (C : G.Ty _ a) (t : L.Term _ a) →
  ((z : S¹) → represented C t z ≃ Phase.Observation (Phase.with-phase z)) → ⊥
unrepresentable C t matches = Phase.no-coherent-section
  (λ r → paths (Phase.phase (Phase.X.Predicate.restore (Phase.old true) r)))
  where
  initial : represented C t base
  initial = invEq (matches base) refl

  paths : (z : S¹) → base ≡ z
  paths z = fst (matches z) initial

-- In the reflected language the same two receipts are term values. Its
-- object-language identity family can ask directly for their path.
module R = ReflectedCalculus.Syntax Bool (λ _ _ → ⊥)
module Read = R.Model Bool Phase.Evidence (λ _ q → q) (λ b → b) (λ _ _ ())

issue : R.Ty R.empty
issue = R.reply (R.atom true)
reference : R.Con
reference = R.empty R.▻ issue
sighted : R.Ty reference
sighted = R.pull issue (R.weaken {a = issue})
screen : R.Con
screen = reference R.▻ sighted
AtScreen : R.Ty screen
AtScreen = R.pull sighted (R.weaken {a = sighted})

requested : R.Ty screen
requested = R.idT AtScreen (R.inst (R.var {Γ = R.empty} {a = issue}) (R.weaken {a = sighted})) (R.var {a = sighted})

capture : Phase.X.Full → Read.Env screen
capture x = (tt* , base) , Phase.phase x

exact : (x : Phase.X.Full) → Read.El requested (capture x) ≡ Phase.Observation x
exact _ = refl

no-unconditional-resident : R.Tm screen requested → ⊥
no-unconditional-resident t = Phase.no-coherent-section
  (λ r → Read.val t (capture (Phase.X.Predicate.restore (Phase.old true) r)))

-- Seal the continuation with its evidence hole as an extra declaration.
-- Splicing the sealed code at any actual receipt returns that very path,
-- including distinct windings of the reference phase.
paid : R.Con
paid = screen R.▻ requested
result : R.Ty paid
result = R.pull requested (R.weaken {a = requested})
resident : ∀ {Γ} → R.Tm Γ (R.codeT paid result)
resident = R.box paid (R.var {a = requested})
resume : R.Tm paid (R.pull result R.ident)
resume = R.splice (resident {Γ = paid}) R.ident

recovery : (x : Phase.X.Full) (p : Phase.Observation x) → Read.val resume (capture x , p) ≡ p
recovery _ _ = refl
