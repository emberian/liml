{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxObservationLanguage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (hProp; isPropΠ; isPropΣ; isOfHLevelLift; isOfHLevel≃)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥*)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Relation.Nullary.Properties using (Collapsible≡→isSet)
import Cubical.HITs.PropositionalTruncation as Tr
import ConversionSyntaxObservation
import ResidentProtocol as RP

module For {w c r} (S : RP.Signature w c r) {a} (A : RP.Signature.World S → Type a)
           (cmdSet : (x : RP.Signature.World S) → isSet (RP.Signature.Command S x))
           (resultSet : (x : RP.Signature.World S) → isSet (A x)) where
  open ConversionSyntaxObservation.For S A
  open RP.Signature S

  fact : ∀ {x} (p : P.Program A x) (t : Probe x) → isProp (Match p t)
  fact {x} (P.ret b) (returns z) = isOfHLevelLift 1 (resultSet x b z)
  fact (P.ret _) (waiting _) = isProp⊥*
  fact (P.ret _) (offer _ _ _) = isProp⊥*
  fact (P.call _ _) (returns _) = isProp⊥*
  fact {x} (P.call o _) (waiting d) = isOfHLevelLift 1 (cmdSet x o d)
  fact {x} (P.call o k) (offer d v t) = isPropΣ (cmdSet x o d)
    (λ e → fact (subst (Continuation x) e k v) t)

  private
    prop-preserves : ∀ {x} (p q : P.Program A x) → isProp (Preserves p q)
    prop-preserves p q = isPropΠ λ t → isPropΠ λ _ → fact q t

  program-set : ∀ x → isSet (P.Program A x)
  program-set x = Collapsible≡→isSet (λ p q → (λ path → complete cmdSet p q (sound path)) ,
    λ h j → cong (complete cmdSet p q) (prop-preserves p q (sound h) (sound j)))

  full-abstraction : ∀ {x} (p q : P.Program A x) → (p ≡ q) ≃ Preserves p q
  full-abstraction {x} p q = propBiimpl→Equiv (program-set x p q) (prop-preserves p q)
    sound (complete cmdSet p q)

  module Languages (u : Level) where
    Lang : World → Type (ℓ-max level (ℓ-suc u))
    Lang x = Probe x → hProp u

    PrefixClosed : ∀ {x} → Lang x → Type (ℓ-max level u)
    PrefixClosed {x} L = (o : Command x) (v : Answer x o) (t : Probe (next x o v)) →
                         L (offer o v t) .fst → L (waiting o) .fst

    -- A candidate language is specified by its answers to experiments.
    -- Its formal derivative asks which experiments succeed after a reply.
    -- Accessibility of all derivatives is the well-foundedness requirement.
    derivative : ∀ {x} → Lang x → (o : Command x) → (v : Answer x o) → Lang (next x o v)
    derivative L o v t = L (offer o v t)

    data Grammar {x} (L : Lang x) : Type (ℓ-max level (ℓ-suc u)) where
      terminal : (b : A x) → L (returns b) .fst →
                 ((z : A x) → L (returns z) .fst → b ≡ z) →
                 ((o : Command x) → L (waiting o) .fst → ⊥) →
                 PrefixClosed L → Grammar L
      pending : (o : Command x) → L (waiting o) .fst →
                ((d : Command x) → L (waiting d) .fst → o ≡ d) →
                ((b : A x) → L (returns b) .fst → ⊥) →
                PrefixClosed L → ((v : Answer x o) → Grammar (derivative L o v)) → Grammar L

    Represents : ∀ {x} → Lang x → P.Program A x → Type (ℓ-max level u)
    Represents L p = (t : Probe _) → L t .fst ≃ Match p t

    Realization : ∀ {x} → Lang x → Type (ℓ-max level u)
    Realization {x} L = Σ[ p ∈ P.Program A x ] Represents L p

    -- A real program supplies the root label, excludes competing roots,
    -- and supplies the derivative exactly at the supplied reply.
    describe : ∀ {x} {L : Lang x} (p : P.Program A x) → Represents L p → Grammar L
    describe (P.ret b) h = terminal b (invEq (h (returns b)) (lift refl))
      (λ z k → lower (h (returns z) .fst k)) (λ o k → lower (h (waiting o) .fst k))
      (λ o v t k → Empty.rec (lower (h (offer o v t) .fst k)))
    describe {L = L} (P.call o k) h = pending o (invEq (h (waiting o)) (lift refl))
      (λ d e → lower (h (waiting d) .fst e)) (λ b e → lower (h (returns b) .fst e))
      (λ d v t e → invEq (h (waiting d)) (lift (fst (h (offer d v t) .fst e))))
      (λ v → describe {L = derivative L o v} (k v) (λ t → h (offer o v t) ∙ₑ advance cmdSet o k v t))

    build : ∀ {x} {L : Lang x} → Grammar L → P.Program A x
    build (terminal b _ _ _ _) = P.ret b
    build (pending o _ _ _ _ sub) = P.call o (λ v → build (sub v))

    correct : ∀ {x} {L : Lang x} (g : Grammar L) → Represents L (build g)
    correct {L = L} (terminal b root only closed prefix) (returns z) =
      propBiimpl→Equiv (L _ .snd) (fact (P.ret b) (returns z))
        (λ h → lift (only z h)) (λ h → subst (λ y → L (returns y) .fst) (lower h) root)
    correct {L = L} (terminal b root only closed prefix) (waiting d) =
      propBiimpl→Equiv (L _ .snd) isProp⊥* (λ h → lift (closed d h)) (λ h → Empty.rec (lower h))
    correct {L = L} (terminal b root only closed prefix) (offer d v t) =
      propBiimpl→Equiv (L _ .snd) isProp⊥* (λ h → lift (closed d (prefix d v t h))) (λ h → Empty.rec (lower h))
    correct {L = L} (pending o root only closed prefix sub) (returns z) =
      propBiimpl→Equiv (L _ .snd) isProp⊥* (λ h → lift (closed z h)) (λ h → Empty.rec (lower h))
    correct {L = L} (pending o root only closed prefix sub) (waiting d) =
      propBiimpl→Equiv (L _ .snd) (isOfHLevelLift 1 (cmdSet _ o d))
        (λ h → lift (only d h)) (λ h → subst (λ y → L (waiting y) .fst) (lower h) root)
    correct {x} {L} (pending o root only closed prefix sub) (offer d v t) =
      propBiimpl→Equiv (L _ .snd) (fact tree (offer d v t))
        (λ h → at-label d (only d (prefix d v t h)) v t .fst h)
        (λ h → invEq (at-label d (fst h) v t) h)
      where
      k : Continuation x o
      k v = build (sub v)
      tree : P.Program A x
      tree = P.call o k
      Clause : Command x → Type (ℓ-max level u)
      Clause d = (v : Answer x d) (t : Probe (next x d v)) → L (offer d v t) .fst ≃ Match tree (offer d v t)
      at-label : (d : Command x) → o ≡ d → Clause d
      at-label d = J (λ d _ → Clause d) (λ v t → correct (sub v) t ∙ₑ invEquiv (advance cmdSet o k v t))
        where open import Cubical.Foundations.Equiv using (invEquiv)

    unique : ∀ {x} (L : Lang x) → isProp (Realization L)
    unique L (p , ep) (q , eq) = Σ≡Prop (λ t → isPropΠ λ s →
      isOfHLevel≃ 1 (L s .snd) (fact t s)) (complete cmdSet p q (λ t h → eq t .fst (invEq (ep t) h)))

    recognizable : ∀ {x} (L : Lang x) → Tr.∥ Grammar L ∥₁ ≃ Realization L
    recognizable L = propBiimpl→Equiv Tr.squash₁ (unique L)
      (Tr.rec (unique L) (λ g → build g , correct g)) (λ { (p , h) → Tr.∣ describe p h ∣₁ })
