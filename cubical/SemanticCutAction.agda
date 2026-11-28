{-# OPTIONS --cubical --safe --guardedness #-}
module SemanticCutAction where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rCancel)
import PureLambdaSyntax as L
import DependentInterfaceCompositionLaw

module Model {ℓ} (K T : Type ℓ) where
  module Law = DependentInterfaceCompositionLaw.Model K T
  module I = Law.I

  -- A path of cuts supplies an actual map carrying the world's environment
  -- track. Open semantic paths, including external clock paths, are allowed.
  along : ∀ {Γ} {Ω Θ : I.Context Γ} → Ω ≡ Θ → I.Map Ω Θ
  along {Ω = Ω} = J (λ Θ _ → I.Map Ω Θ) I.identity

  along-id : ∀ {Γ} (Ω : I.Context Γ) → along (refl {x = Ω}) ≡ I.identity
  along-id Ω = JRefl (λ Θ _ → I.Map Ω Θ) I.identity

  along-syntax : ∀ {Γ} {Ω Θ : I.Context Γ} (p : Ω ≡ Θ) →
    Path (L.Sub Γ Γ) (I.syntax-map (along p)) L.idS
  along-syntax {Γ} {Ω} = J (λ Θ p → Path (L.Sub Γ Γ) (I.syntax-map (along p)) L.idS)
    (λ i v → I.syntax-map (along-id Ω i) v)

  along-world : ∀ {Γ} {Ω Θ : I.Context Γ} (p : Ω ≡ Θ) (w : I.World Θ) →
    I.on (along p) w ≡ transport (λ i → I.World (p (~ i))) w
  along-world {Ω = Ω} = J
    (λ Θ p → (w : I.World Θ) → I.on (along p) w ≡ transport (λ i → I.World (p (~ i))) w)
    (λ w → cong (λ m → I.on m w) (along-id Ω) ∙ sym (transportRefl w))

  along-compose : ∀ {Γ} {Ω Θ Ξ : I.Context Γ} (p : Ω ≡ Θ) (q : Θ ≡ Ξ) →
    along (p ∙ q) ≡ I.compose (along p) (along q)
  along-compose {Γ} {Ω} p q = J
    (λ Θ p → ∀ {Ξ} (q : Θ ≡ Ξ) → along (p ∙ q) ≡ I.compose (along p) (along q))
    (λ q → cong along (sym (lUnit q)) ∙ sym (Law.map-unit-left (along q)) ∙
      cong (λ m → I.compose m (along q)) (sym (along-id Ω))) p q

  along-undo : ∀ {Γ} {Ω Θ : I.Context Γ} (p : Ω ≡ Θ) →
    I.compose (along p) (along (sym p)) ≡ I.identity
  along-undo {Ω = Ω} p = sym (along-compose p (sym p)) ∙ cong along (rCancel p) ∙ along-id Ω

  along-triangle : ∀ {Γ} {Ω Θ Ξ : I.Context Γ}
    (p : Ω ≡ Θ) (q : Θ ≡ Ξ) (r : Ω ≡ Ξ) → Square p r refl q →
    along r ≡ I.compose (along p) (along q)
  along-triangle {Ω = Ω} p q r square =
    cong (λ z → along (fst z)) (isContr→isProp (isContrSinglP (λ i → Ω ≡ q i) p)
      (r , square) (p ∙ q , compPath-filler p q))
    ∙ along-compose p q

  -- Move arbitrary external maps between changed cuts. This equivalence
  -- preserves their entire mapping space, including paths of track evidence.
  move : ∀ {Γ Δ} {Ω Ω′ : I.Context Γ} {Θ Θ′ : I.Context Δ} →
    Ω ≡ Ω′ → Θ ≡ Θ′ → I.Map Ω Θ ≃ I.Map Ω′ Θ′
  move p q = pathToEquiv (λ i → I.Map (p i) (q i))

  move-identity : ∀ {Γ} {Ω Ω′ : I.Context Γ} (p : Ω ≡ Ω′) →
    fst (move p p) (I.identity {Ω = Ω}) ≡ I.identity
  move-identity p = fromPathP {A = λ i → I.Map (p i) (p i)} (λ i → I.identity)

  move-compose : ∀ {Γ Δ Ξ} {Ω Ω′ : I.Context Γ} {Θ Θ′ : I.Context Δ} {Υ Υ′ : I.Context Ξ}
    (p : Ω ≡ Ω′) (q : Θ ≡ Θ′) (r : Υ ≡ Υ′) (f : I.Map Ω Θ) (g : I.Map Θ Υ) →
    fst (move p r) (I.compose f g) ≡ I.compose (fst (move p q) f) (fst (move q r) g)
  move-compose p q r f g = fromPathP {A = λ i → I.Map (p i) (r i)} (λ i →
    I.compose (transport-filler (λ j → I.Map (p j) (q j)) f i)
              (transport-filler (λ j → I.Map (q j) (r j)) g i))

  move-route : ∀ {Γ Δ} {Ω Ω′ : I.Context Γ} {Θ Θ′ : I.Context Δ}
    (p : Ω ≡ Ω′) (q : Θ ≡ Θ′) (m : I.Map Ω Θ) →
    fst (move p q) m ≡ I.compose (along (sym p)) (I.compose m (along q))
  move-route {Ω = Ω} {Θ = Θ} p q = J
    (λ Ω′ p → ∀ {Θ′} (q : Θ ≡ Θ′) (m : I.Map Ω Θ) →
      fst (move p q) m ≡ I.compose (along (sym p)) (I.compose m (along q)))
    (λ q m → J (λ Θ′ q → fst (move (refl {x = Ω}) q) m ≡
      I.compose (along (refl {x = Ω})) (I.compose m (along q)))
      (transportRefl m ∙ sym (Law.map-unit-right m) ∙ sym (Law.map-unit-left (I.compose m I.identity))
       ∙ (λ i → I.compose (along-id Ω (~ i)) (I.compose m (along-id Θ (~ i))))) q) p q
