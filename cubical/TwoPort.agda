{-# OPTIONS --cubical --safe --guardedness #-}
module TwoPort where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.Equiv.Base using (_≃_; idEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; not≢const)
open import Cubical.Data.Empty using (⊥; isProp⊥) renaming (rec to absurd)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.PropositionalTruncation.Base
import Cubical.HITs.PropositionalTruncation.Properties as Trunc

-- An interface comes with mere evidence of its cardinality. A labeling
-- cannot be recovered by projecting the second field.
TwoPort : Type₁
TwoPort = Σ[ X ∈ Type₀ ] ∥ Bool ≃ X ∥₁

standard : TwoPort
standard = Bool , ∣ idEquiv Bool ∣₁

Address : TwoPort → Type₀
Address = fst

swap : standard ≡ standard
swap i = ua notEquiv i , cert i
  where
  cert : PathP (λ i → ∥ Bool ≃ ua notEquiv i ∥₁)
               ∣ idEquiv Bool ∣₁ ∣ idEquiv Bool ∣₁
  cert = isProp→PathP (λ _ → squash₁) _ _

rename : (p : Bool) → subst Address swap p ≡ not p
rename = uaβ notEquiv

-- Both transports compute, including the distinction at their endpoints.
port₀ : subst Address swap false ≡ true
port₀ = refl

port₁ : subst Address swap true ≡ false
port₁ = refl

-- A section must respect swap since it is a dependent function.
no-default : ((I : TwoPort) → Address I) → ⊥
no-default pick = not≢const p (sym (rename p) ∙ fromPathP (λ i → pick (swap i)))
  where
  p = pick standard

-- A board assigns a type of open-slot witnesses to each port.
Board : (I : TwoPort) → Type₁
Board I = Address I → Type₀

Owned : (I : TwoPort) → Type₁
Owned I = Σ[ b ∈ Board I ] Σ[ p ∈ Address I ] b p

owned-swap : (o : Owned standard)
           → (subst Owned swap o) .snd .fst ≡ not (o .snd .fst)
owned-swap o = sym (fromPathP {A = λ i → Address (swap i)}
                      (λ i → subst-filler Owned swap o i .snd .fst))
             ∙ rename (o .snd .fst)

-- Filling an owned slot leaves a witness at q exactly when the old board
-- supplies one there and q differs from the filled address.
fill : (I : TwoPort) → Owned I → Board I
fill _ (b , p , w) q = Σ[ old ∈ b q ] ((q ≡ p) → ⊥)

closed-at-target : (I : TwoPort) (o : Owned I)
                 → fill I o (o .snd .fst) → ⊥
closed-at-target _ _ (_ , other) = other refl

-- Reindexing a fill and filling the reindexed witness give equal boards.
fill-natural : {I J : TwoPort} (r : I ≡ J) (o : Owned I)
             → subst Board r (fill I o) ≡ fill J (subst Owned r o)
fill-natural r o = fromPathP (λ i → fill (r i) (subst-filler Owned r o i))

-- A two-turn perfect-information game. The opponent selects p. To win,
-- return a port q and evidence that q differs from p.
Other : (X : Type₀) → X → Type₀
Other X p = Σ[ q ∈ X ] ((q ≡ p) → ⊥)

UniqueReply : Type₀ → Type₀
UniqueReply X = (p : X) → isContr (Other X p)

-- At the labeled presentation, the only reply is the Boolean complement.
private
  uniqueBit : (p q : Bool) → ((q ≡ p) → ⊥) → not p ≡ q
  uniqueBit false false apart = absurd (apart refl)
  uniqueBit false true  apart = refl
  uniqueBit true  false apart = refl
  uniqueBit true  true  apart = absurd (apart refl)

  bitReply : UniqueReply Bool
  bitReply p .fst = not p , not≢const p
  bitReply p .snd (q , apart) =
    Σ≡Prop (λ _ → isPropΠ (λ _ → isProp⊥)) (uniqueBit p q apart)

-- Uniqueness is a proposition, so the mere existence of a labeling
-- suffices to transfer it. Taking its center yields actual response data.
unique-reply : (I : TwoPort) → UniqueReply (Address I)
unique-reply (X , label) = Trunc.rec (isPropΠ (λ _ → isPropIsContr))
  (λ e → subst UniqueReply (ua e) bitReply) label

respond : (I : TwoPort) (p : Address I) → Other (Address I) p
respond I p = unique-reply I p .fst

respond-natural : {I J : TwoPort} (r : I ≡ J) (p : Address I)
                → subst Address r (respond I p .fst)
                ≡ respond J (subst Address r p) .fst
respond-natural r p = fromPathP
  (λ i → respond (r i) (subst-filler Address r p i) .fst)

-- Realize the game on an initially open board. Filling the observed
-- address p leaves a concrete, usable open witness at the responding port.
initial-move : (I : TwoPort) → Address I → Owned I
initial-move _ p = (λ _ → Unit) , p , tt

next-open : (I : TwoPort) (p : Address I)
          → Σ[ q ∈ Address I ] fill I (initial-move I p) q
next-open I p = let q , apart = respond I p in q , tt , apart

-- Committing to a single q before seeing p loses, even on a labeled board.
blind-loses : (I : TwoPort)
           → (Σ[ q ∈ Address I ] ((p : Address I) → (q ≡ p) → ⊥)) → ⊥
blind-loses _ (q , wins) = wins q refl
