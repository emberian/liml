{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedSelection where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ≡Prop)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Relation.Nullary using (Discrete→isSet)
open import PureLambdaDiscrete using (varDiscrete)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeRequestSource as Source
import GenerativeRequestSubstitution as Written
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundMap as Map
import GenerativeReflectedEnvironment as Rep
import GenerativeReflectedMaps as Maps
import GenerativeReflectedRequest as Code

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open Rep.For Atom Edge using (Fields; declare-grant; module R)
  open Fields
  open Maps.For Atom Edge using (relabel; under-reply; regraft; Ticket)
  open Code.For Atom Edge using (Request; request; select; elaborate; cast-grant)
  private variable
    Γ Δ : L.Ctx
    Ω : R.Con
    α β : O.Layout Γ

  Owner : (α : O.Layout Γ) → Q.Slots Γ → Type
  Owner α (Q.slots k w d c) = (O.owner α w ≡ k) × (O.owner (O.ticket α k) c ≡ d)

  ownership : (α : O.Layout Γ) (d : Q.Slots Γ) → isProp (Owner α d)
  ownership α (Q.slots k w d c) = isProp× (Discrete→isSet varDiscrete _ _) (Discrete→isSet varDiscrete _ _)

  lower : ∀ (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) (d : Source.Request T) →
    Σ (Q.Slots Γ) (Owner (O.lower-layout g T))
  lower g V d = Q.lower g d , D.permit-owned , D.callback-owned
    where module D = O.Lower g V d using (permit-owned; callback-owned)

  carry : (f : Map.Map α β) (d : Q.Slots _) → Owner α d → Owner β (Map.move-slots f d)
  carry f (Q.slots k w d c) (p , q) =
    (Map.owns f w ∙ cong (Map.keys f) p) ,
    (Map.owns (Map.lift-reply f k) c ∙ cong (Map.keys (Map.lift-reply f k)) q)

  cast-map : (f : Map.Map α β) (e : Fields β Ω) (v : L.Var _ L.ticket) {k : L.Var _ L.key} (p : O.owner α v ≡ k) →
    cast-grant (relabel f e) v p ≡ cast-grant e (Map.tickets f v) (Map.owns f v ∙ cong (Map.keys f) p)
  cast-map f e v p = sym (substComposite (Ticket e) (Map.owns f v) (cong (Map.keys f) p)
    (grant e (Map.tickets f v)))

  -- Both slots after the arrival depend on the actual requested key.
  natural : (f : Map.Map α β) (e : Fields β Ω) (d : Q.Slots _) (proof : Owner α d) →
    select α d (fst proof) (snd proof) (relabel f e) ≡
    select β (Map.move-slots f d) (fst (carry f d proof)) (snd (carry f d proof)) e
  natural {α = α} {β = β} f e (Q.slots k w d c) (p , q) i = request
    (address e (Map.keys f k)) (cast-map f e w p i) (fst (arms i)) (snd (arms i))
    where
    next = declare-grant e (Map.keys f k)
    lifted = Map.lift-reply f k
    Arm = Σ _ (λ r → R.Tm _ (R.reply r))
    read : Fields (O.ticket α k) _ → Arm
    read z = address z d , cast-grant z c q
    arms : read (declare-grant (relabel f e) k) ≡
      (address next (Map.keys lifted d) , cast-grant next (Map.tickets lifted c)
        (Map.owns lifted c ∙ cong (Map.keys lifted) q))
    arms = cong read (sym (under-reply f k e)) ∙ ΣPathP (refl , cast-map lifted next c q)

  emit : (α : O.Layout Γ) → Σ (Q.Slots Γ) (Owner α) → Fields α Ω → Request Ω
  emit α (d , p , q) e = select α d p q e

  abstract
    source : (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) (d : Source.Request T) (e : Fields (O.lower-layout g T) Ω) →
      emit (O.lower-layout g T) (lower g V d) e ≡ elaborate g V d e
    source g V d e = refl

    commutes : (f : Map.Map α β) (e : Fields β Ω) (d : Σ (Q.Slots _) (Owner α)) (b : Σ (Q.Slots _) (Owner β)) →
      Map.move-slots f (fst d) ≡ fst b → emit α d (relabel f e) ≡ emit β b e
    commutes {β = β} f e (d , proof) b same = natural f e d proof ∙ cong (λ z → emit β z e)
      (Σ≡Prop (ownership β) {u = Map.move-slots f d , carry f d proof} {v = b} same)
