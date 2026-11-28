{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceCut where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Empty.Base using (⊥)
import PureLambdaSyntax as L
import PureLambdaDenotation
import DependentInterface
import DependentInterfaceNormalization
import TypedHandoff
import TwoPort
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; idEquiv; invEq; secEq; fiber; _∙ₑ_)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.HITs.Pushout.Base using (Pushout; inl)
import FiberGrowth

-- A world holds the saved source environment and one received answer.
-- The body, its transported warrant, and the continuation are the ones
-- executed by TypedHandoff.screenshot.
module Cut {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module H = TypedHandoff.Handoff X F
  module M = H.M
  module I = DependentInterface.Model X (Unit* {ℓ})
  module D = PureLambdaDenotation.Model X (Unit* {ℓ})

  Γ = L.∅ L.▻ L.key L.▻ L.key L.▻ L.ticket

  empty-env : D.Env L.∅
  empty-env ()

  variables : H.Replies → D.Env Γ
  variables z = D.extend (D.extend (D.extend empty-env (H.from (fst z))) (H.to (fst z))) tt*

  Ω : I.Context Γ
  I.World Ω = H.Replies
  I.env Ω = variables

  origin target : H.Replies → X
  origin z = H.from (fst z)
  target z = H.to (fst z)

  -- At a fixed world the saved environment can resume with any admissible
  -- answer. The second argument can differ from the answer stored in z.
  actual : (z : H.Replies) → F (target z) → F (origin z)
  actual z v = M.result (M.body H.screenshot) (fst z) (v , tt*)

  Permit : I.Family Ω L.key
  Permit z q = F q

  TicketAt : I.Family (I.extend Ω Permit) L.ticket
  TicketAt (z , q , permit) t = F q

  request : I.Typed {Ω = Ω} Permit
  request = L.var (L.vs L.vz) , λ z → M.meaning (M.rehydrate M.ident) (fst z)

  reply : I.Typed {Ω = Ω} (I.at {Ω = Ω} {A = Permit} TicketAt request)
  reply = L.var L.vz , snd

  archive : I.Typed {Ω = Ω} (I.Sum {Ω = Ω} Permit TicketAt)
  archive = I.pack {Ω = Ω} {A = Permit} {B = TicketAt} request reply

  -- The erased ticket is unit. The displayed argument is the actual
  -- reply at the requested key and is available to the method body.
  Argument : I.Family Ω L.ticket
  Argument z _ = F (target z)

  Outcome : I.Family (I.extend Ω Argument) L.key
  Outcome (z , token , v) k =
    (k ≡ origin z) × (Σ[ output ∈ F (origin z) ] output ≡ actual z v)

  methodBody : I.Typed {Ω = I.extend Ω Argument} Outcome
  methodBody = L.var (L.vs (L.vs (L.vs L.vz))) , λ { (z , token , v) → refl , actual z v , refl }

  method : I.Typed {Ω = Ω} (I.Pi {Ω = Ω} Argument Outcome)
  method = I.bind {Ω = Ω} {A = Argument} {B = Outcome} methodBody

  received : I.Typed {Ω = Ω} Argument
  received = I.second {Ω = Ω} {A = Permit} {B = TicketAt} archive

  invoke : I.Typed {Ω = Ω} (I.at {Ω = Ω} {A = Argument} Outcome received)
  invoke = I.call {Ω = Ω} {A = Argument} {B = Outcome} method received

  emitted : (z : H.Replies) → F (origin z)
  emitted z = fst (snd (snd invoke z))

  run-value : (z : H.Replies) → emitted z ≡ actual z (snd z)
  run-value z = snd (snd (snd invoke z))

  request-warrant : (z : H.Replies) → snd (I.first {Ω = Ω} {A = Permit} {B = TicketAt} archive) z
    ≡ subst F (H.outbound (fst z)) (snd (fst z))
  request-warrant z = refl

  module Normalize = DependentInterfaceNormalization.Model X (Unit* {ℓ})
  module Result = Normalize.At Ω (I.at {Ω = Ω} {A = Argument} Outcome received)

  arity-normal : fst (Result.normalize invoke) ≡ L.atomK (L.head (L.vs (L.vs L.vz)))
  arity-normal = refl

  -- The output belongs to the fixed return fiber, even when the key itself
  -- has nontrivial paths. Projecting the normalization path into this
  -- fiber needs no discreteness assumption on names.
  normal-return : (z : H.Replies) → F (origin z)
  normal-return z = fst (snd (snd (Result.observe (Result.emit (Result.normalize invoke)) z)))

  normal-run : (z : H.Replies) → normal-return z ≡ actual z (snd z)
  normal-run z = sym (cong (λ o → fst (snd (snd o))) (λ i → Result.observes invoke i z)) ∙ run-value z

  -- For a given archive the entire normalized continuation is the inverse
  -- transport on replies. In particular it preserves distinctions within
  -- the fiber, including higher identity data.
  replies≃returns : (g : M.Env) → F (H.to g) ≃ F (H.from g)
  replies≃returns g = (λ v → normal-return (g , v)) ,
    subst isEquiv (sym (funExt (λ v → normal-run (g , v))))
      (snd (substEquiv F (sym (H.outbound g))))

  -- A fiber may grow by attaching a patch along an overlapping boundary.
  -- A policy is evaluated on the actual readback of this resident. The
  -- result classifies extensions of precisely the archived proof section.
  module Growth {m : Level} (g : M.Env) {Old Fresh Boundary : Type ℓ}
                (left : Boundary → Old) (right : Boundary → Fresh)
                (chart : Pushout left right ≃ F (H.to g)) (P : F (H.from g) → Type m) where
    private
      output = chart ∙ₑ replies≃returns g
      R = F (H.from g)
      pre : ∀ {U : Type ℓ} (e : U ≃ R) → ((r : R) → P r) → (a : U) → P (fst e a)
      pre e s a = s (fst e a)

    module Patch = FiberGrowth.Growth left right (λ a → P (fst output a))

    all-returns : ((r : R) → P r) ≃ Patch.Section
    all-returns = pre output ,
      EquivJ (λ _ e → isEquiv (pre e)) (snd (idEquiv ((r : R) → P r))) output

    keep : ((r : R) → P r) → Patch.Saved
    keep s v = s (normal-return (g , fst chart (inl v)))

    chart-extensions : (saved : Patch.Saved) → fiber keep saved ≃ fiber Patch.restrict saved
    chart-extensions saved = Σ-cong-equiv-fst {B = λ s → Patch.restrict s ≡ saved} all-returns

    obligations : (saved : Patch.Saved) → fiber keep saved ≃ Patch.Residual saved
    obligations saved = chart-extensions saved ∙ₑ Patch.growth-obligations saved

    module Await (saved : Patch.Saved) where
      module Request = Patch.Await saved

      -- The existing resident asks for the patch and its boundary paths.
      -- Its actual reply installs a policy over normalized returns together
      -- with the equality witnessing agreement with the archived evidence.
      install : (d : Patch.Residual saved) → fiber keep saved
      install d = invEq (chart-extensions saved)
        (Request.VM.value Request.resident (Request.answer d))

      computes : (d : Patch.Residual saved) (x : Pushout left right) →
        fst (install d) (fst output x) ≡ Patch.extend saved d x
      computes d x = cong (λ e → fst e x)
        (secEq (chart-extensions saved) (Request.VM.value Request.resident (Request.answer d)))

module Ports = Cut TwoPort.TwoPort TypedHandoff.Address

saved : TwoPort.standard ≡ TwoPort.standard → Bool → Bool → Ports.H.Replies
saved p permit reply =
  Ports.M.sourceEnv (TwoPort.standard , TwoPort.standard , p , lift permit) , lift reply

-- Both runs offer the same key, bit and warrant input. A changed route
-- changes the answer inside the fixed origin fiber after readback.
normal-route-separates : (u v : Bool) →
  lower (Ports.normal-return (saved TwoPort.swap u v)) ≡ lower (Ports.normal-return (saved refl u v)) → ⊥
normal-route-separates u v eq = TypedHandoff.route-observable u v
  (sym (cong lower (Ports.normal-run (saved TwoPort.swap u v))) ∙ eq ∙ cong lower (Ports.normal-run (saved refl u v)))
