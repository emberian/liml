{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedPhase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.S1 using (S¹; base)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeGuardedFamily as S
import GenerativeGuardedFamilyModel as Run
import GenerativeObservationSource as O
import GenerativePairPhase as Phase
import GenerativePairPhaseResident as Boundary

-- One method label (inspect the supplied warrant's phase) and one
-- literal (the reference phase) suffice. Both are data in the source.
sig : S.Signature
S.Signature.Sort sig = Unit
S.Signature.Method sig = Unit
S.Signature.result sig _ = tt
S.Signature.Constant sig _ = Unit

module F = S.Language sig
module Machine = Run.Model sig Bool Unit (λ b _ → Phase.Evidence b)

private
  as-phase : ∀ b → Phase.Evidence b → S¹
  as-phase false ()
  as-phase true z = z

-- At a revoked cut the observer still has its ordinary source ticket.
-- Reading its actual proof requires a distinct live permission.
table : Machine.Base.Registry
Machine.Base.Registry.Carrier table _ = S¹
Machine.Base.Registry.literal table _ = base
Machine.Base.Registry.Permit table c _ _ = c ≡ true
Machine.Base.Registry.read table _ _ (k , _ , w) _ = as-phase k w

module Reader = Machine.At table
private module W = Machine.W

prior = G.snoc Phase.T (G.sigma Phase.A Phase.B)
issued = G.snoc prior Phase.C

private
  V : G.Valid prior
  V = G.snocV (G.snocV G.rootV G.nameF) (G.sigmaF G.nameF (G.replyF (G.var L.vz)))
  fresh = G.replyF {T = prior} (G.var (L.vs L.vz))
  valid = G.snocV V fresh

receipt : O.Operand issued
receipt = O.pay (L.var (L.vs (L.vs L.vz))) (L.var L.vz) (G.var (L.vs (L.vs L.vz))) (G.var L.vz)

obligation : F.Authored issued []
obligation = F.ask tt receipt (F.same (F.constant tt) (F.bound F.here))

-- The earlier paid observation becomes a named handle for the
-- reference-to-result path in the new displayed telescope.
screen : F.Telescope issued (tt ∷ [])
screen = F.assumed (F.inspected F.root tt receipt) (F.same (F.constant tt) (F.bound F.here))

private
  observe : Phase.X.Full → S¹
  observe x = as-phase (fst p) (snd (snd p))
    where p = Machine.read-at (W.I.env (W.B.worlds issued) x) (W.read-vars {s = issued} (W.B.variables valid) x) receipt

  top : (γ : W.I.World (W.B.worlds prior)) (v : Unit) (h : W.B.El Phase.C (W.I.env (W.B.worlds prior) γ) v) →
    W.read-vars {s = issued} (W.B.variables valid) (γ , v , h) L.vz ≡ h
  top γ v h =
    (λ i → W.read-enter {s = prior} {A = Phase.C} (W.B.variables V) (W.B.formed (W.B.variables V) fresh) γ v h i L.vz)
    ∙ cong (λ p → transport (λ i → Phase.Evidence (p (~ i))) h) (sym (lUnit refl))
    ∙ transportRefl h

  reading : (x : Phase.X.Full) → observe x ≡ Phase.phase x
  reading x@((((_ , true , _) , pair , hpair)) , v , h) =
    cong (as-phase true) (top (fst x) v h)
  reading ((((_ , false , _) , pair , hpair)) , v , ())

-- The new authored family presents the old inexpressible predicate
-- under exactly the read permission supplied at this vat.
exact : (c : Bool) (x : Phase.X.Full) →
  Reader.predicate valid obligation c x ≃ ((c ≡ true) × Phase.Observation x)
exact c x = Σ-cong-equiv-snd (λ _ → pathToEquiv (λ i → base ≡ reading x i))

revoked : (x : Phase.X.Full) → Reader.predicate valid obligation false x → ⊥
revoked x p = false≢true (fst (fst (exact false x) p))

enabled : (x : Phase.X.Full) → Reader.predicate valid obligation true x ≃ Phase.Observation x
enabled x = exact true x ∙ₑ isoToEquiv (iso snd (λ h → refl , h) (λ _ → refl)
  (λ { (permit , h) i → isSetBool true true refl permit i , h }))

witness : Reader.predicate valid obligation true (Phase.with-phase base)
witness = invEq (enabled (Phase.with-phase base)) refl

cannot-solve-globally : Phase.X.Predicate.every (Reader.predicate valid obligation true) (Phase.old true) → ⊥
cannot-solve-globally all = Phase.no-coherent-section
  (λ r → fst (enabled (Phase.X.Predicate.restore (Phase.old true) r)) (all r))

-- The previous arity-indexed syntax still cannot simulate this newly
-- authored family, even at the permitted cut.
private
  previous : ∀ {a} (A : G.Ty _ a) (t : L.Term _ a) → S¹ → Type
  previous A t z = W.B.El A env (W.D.eval t env)
    where env = W.I.env (W.B.worlds issued) (Phase.with-phase z)

strict : ∀ {a} (A : G.Ty _ a) (t : L.Term _ a) →
  ((z : S¹) → previous A t z ≃ Reader.predicate valid obligation true (Phase.with-phase z)) → ⊥
strict A t e = Boundary.unrepresentable A t (λ z → e z ∙ₑ enabled (Phase.with-phase z))
