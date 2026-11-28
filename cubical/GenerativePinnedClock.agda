{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePinnedClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; equivFun)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Bool using (Bool; false; not; notnot; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaNormal as L
import TwoPort as Ports

open import GenerativePinnedPacket public

read : (p : Clock) → Loaded.Proof (L.substT L.idS body)
read p = snd (I.substitute {a = L.key L.⊗ L.ticket} {A = A} (install p) raw)

normalized : Clock → Loaded.Normal
normalized p = Loaded.normalize (L.substT L.idS body , read p)

private
  old-bit : Bool
  old-bit = lower (snd (snd raw origin))

  -- Record the actual two components of the packet while its key moves.
  journey : (p : Clock) → Path (D.Val (L.key L.⊗ L.ticket)) (Ports.standard , tt*) (Ports.standard , tt*)
  journey p i = p i , tt*

  read-bit : (p : Clock) → lower (snd (read p tt*)) ≡ subst Ports.Address (sym p) old-bit
  read-bit p = cong lower (sym (substCommSlice (A origin) (λ z → Address (fst z))
    (λ _ → snd) (sym (I.value-sub (install p) body tt*)) (snd raw origin)))
    ∙ cong (λ q → lower (subst (λ z → Address (fst z)) (sym q) (snd (snd raw origin))))
        (sym (lUnit (journey p)))
    ∙ sym (substCommSlice Address Ports.Address (λ _ → lower) (sym p) (snd (snd raw origin)))

-- Equal normal code and a fixed internal source world still allow
-- different normalized warrants. Equality of packages would imply
-- equality of their raw witnesses, hence of the two observed bits.
same-code : (p q : Clock) → fst (normalized p) ≡ fst (normalized q)
same-code p q = refl

-- Reading the only warrant is invertible on this cut. Together with
-- normalization's fixed-body equivalence this also gives the converse:
-- agreement on the transported address suffices for package equality.
private
  raw-body = L.substT L.idS body

  observation : Loaded.Proof raw-body ≃ Bool
  observation = isoToEquiv (iso (λ h → lower (snd (h tt*)))
    (λ b _ → tt* , lift b) (λ _ → refl) (λ _ → refl))

visible : Clock → Bool
visible p = subst Ports.Address (sym p) old-bit

abstract
  exactly : (p q : Clock) → (normalized p ≡ normalized q) ≃ (visible p ≡ visible q)
  exactly p q =
    invEquiv (Loaded.same-source-path raw-body (read p) (read q))
    ∙ₑ congEquiv {x = read p} {y = read q} observation
    ∙ₑ compPathlEquiv (sym (read-bit p))
    ∙ₑ compPathrEquiv (read-bit q)

  -- Ordinary transport backward along an involutory address exchange.
  flips : (p : Clock) → ((b : Bool) → subst Ports.Address p b ≡ not b) →
    visible p ≡ not old-bit
  flips p exchange = cong (subst Ports.Address (sym p)) (sym (exchange (not old-bit) ∙ notnot old-bit))
    ∙ subst⁻Subst Ports.Address p (not old-bit)

  stationary : visible refl ≡ old-bit
  stationary = substRefl {B = Ports.Address} {x = Ports.standard} old-bit

different-package : normalized Ports.swap ≡ normalized refl → ⊥
different-package eq = not≢const old-bit (sym (flips Ports.swap Ports.rename)
  ∙ equivFun (exactly Ports.swap refl) eq ∙ stationary)

