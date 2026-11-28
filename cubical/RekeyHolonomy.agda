{-# OPTIONS --cubical --safe --guardedness #-}
module RekeyHolonomy where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Bool using (Bool; false; not; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import SourceEquations
import RequestConversion
import TypedHandoff as H
import ResidentPortSyntax as Ports
import TwoPort as I

-- The source has names x,y, an authored path p : x ≡ y, and a warrant
-- u : F x. Begin with a local request that asks at x and returns the
-- reply it receives. Rekeying this binder will introduce both transports.
module Replay {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module Handoff = H.Handoff X F
  open Handoff using (from; to; source; destination; outbound; routeProof)
  open Handoff.M
  module Q = SourceEquations.Laws X F (λ _ q → q)

  local : Q.Request {Γ = envCon} {x = from} {A = F}
  local = Q.request source top (inst source wk) (finish top)

  module Conversion = RequestConversion.At X F (λ _ q → q)
  module Clock = Conversion.Key local destination routeProof

  remote : Q.Request {Γ = envCon} {x = from} {A = F}
  remote = Clock.using-permit (Clock.coded-permit (evidence top))

  image : Image envCon F
  image = archive from source (evidence top) (Q.asking remote)

  issued : (x y : X) → x ≡ y → F x → F y
  issued x y p u = Q.Request.warrant remote (sourceEnv (x , y , p , u))

  replay : (x y : X) → x ≡ y → F x → F y → F x
  replay x y p u v = result (body image) (sourceEnv (x , y , p , u)) (v , tt*)

  request-β : (x y : X) (p : x ≡ y) (u : F x) →
    denote (body image) (sourceEnv (x , y , p , u))
      ≡ P.call (y , subst F p u , (λ _ → x)) (λ v → P.ret (subst F (sym p) v))
  request-β x y p u = refl

  -- Projecting the actual program equality recovers the authored path
  -- point for point, including when both commands share the same key.
  program-clock : (g : Env) →
    cong (Conversion.request-key (from g)) (Clock.program-path g) ≡ outbound g
  program-clock = Clock.exact-clock

  -- A reply *corresponding* to the old warrant returns its original value.
  -- Replaying identical bits at a shared endpoint is a different experiment.
  replay-issued : (x y : X) (p : x ≡ y) (u : F x) → replay x y p u (issued x y p u) ≡ u
  replay-issued x y p u = subst⁻Subst F p u

module Port = Replay I.TwoPort H.Address

outgoing : I.standard ≡ I.standard → Bool → Bool
outgoing p u = lower (Port.issued I.standard I.standard p (lift u))

returned : I.standard ≡ I.standard → Bool → Bool → Bool
returned p u v = lower (Port.replay I.standard I.standard p (lift u) (lift v))

-- Observe both the warrant issued by the screenshot and its returned
-- answer. A vat can supply either reply bit irrespective of the warrant.
observe : I.standard ≡ I.standard → Bool → Bool → Bool × Bool
observe p u v = outgoing p u , returned p u v

stationary : (u v : Bool) → observe refl u v ≡ (u , v)
stationary u v i =
  cong lower (substRefl {B = H.Address} {x = I.standard} (lift u)) i ,
  H.reply-stationary u v i

exchange : (u v : Bool) → observe I.swap u v ≡ (not u , not v)
exchange u v i =
  (Ports.lower-subst {j = ℓ-suc ℓ-zero} I.Address I.swap u ∙ I.rename u) i ,
  H.reply-swapped u v i

-- Even observing only the returned answer excludes every implementation
-- depending just on the endpoint data. Both names are fixed at standard;
-- the quantification allows arbitrary warrant and reply bits.
no-endpoint-replay : (f : Bool → Bool → Bool) →
  ((p : I.standard ≡ I.standard) (u v : Bool) → returned p u v ≡ f u v) → ⊥
no-endpoint-replay f agrees = not≢const false
  (sym (cong snd (exchange false false))
    ∙ agrees I.swap false false
    ∙ sym (agrees refl false false)
    ∙ cong snd (stationary false false))

-- Now let the actual reply determine the next cut. A lexical declaration
-- supplies a typed router F x → X. The original clause consults it on its
-- bound reply, so rekeying must re-open that clause at the pulled-back reply.
module Routing {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module Handoff = H.Handoff X F
  open Handoff using (from; to; source; destination; routeProof)
  open Handoff.M
  module Q = SourceEquations.Laws X F (λ _ q → q)
  module C = RequestConversion.At X F (λ _ q → q)

  Routed = Σ Env (λ g → F (from g) → X)
  routed : Con Routed
  routed = extend envCon (piT (evidence source) name)

  here : Routed → X
  here z = from (fst z)
  Replies = Σ Routed (λ z → F (here z))
  dispatch : Replies → X
  dispatch ((g , router) , v) = router v
  routing-term : Tm Replies (λ _ → X) dispatch
  routing-term = app {B = λ _ → X} (inst top wk) top

  local : Q.Request {Γ = routed} {x = here} {A = λ _ → Flag}
  local = Q.request (inst source wk) (inst top wk) routing-term (finish trueT)
  module Clock = C.Key local (inst destination wk) (inst routeProof wk)
  remote = Clock.using-permit (Clock.coded-permit (evidence top))

  landing : (x y : X) → x ≡ y → F x → (F x → X) → F y → X
  landing x y p u router v =
    stop (Q.asking remote) (sourceEnv (x , y , p , u) , router) (v , tt*)

  landing-β : (x y : X) (p : x ≡ y) (u : F x) (router : F x → X) (v : F y) →
    landing x y p u router v ≡ router (subst F (sym p) v)
  landing-β x y p u router v = refl

-- Each clock interface now also carries the name of a room. The router
-- chooses the room by inspecting the old reply. The two runs end in
-- provably different rooms for *every* choice of warrant and reply.
World = Bool × I.TwoPort
Evidence : World → Type₁
Evidence z = H.Address (snd z)
module Rooms = Routing World Evidence

room : I.standard ≡ I.standard → Bool → Bool → Bool
room p u v = fst (Rooms.landing (false , I.standard) (false , I.standard)
  (λ i → false , p i) (lift u) (λ bit → lower bit , I.standard) (lift v))

different-landings : (u v : Bool) → room I.swap u v ≡ room refl u v → ⊥
different-landings u v same = not≢const v
  (sym (cong snd (exchange u v)) ∙ same ∙ cong snd (stationary u v))
