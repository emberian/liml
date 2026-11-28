{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceActionClock where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import PureLambdaNormal as L
import DependentInterfaceAction
import DependentInterfaceNormalization
import TwoPort as Ports
import TypedHandoff as H

module N = DependentInterfaceNormalization.Model Ports.TwoPort Unit*
private module I = N.I
private module Action = DependentInterfaceAction.Model Ports.TwoPort Unit*

Γ = L.∅ L.▻ L.key

private
  environment : Ports.TwoPort → I.D.Env Γ
  environment k = I.D.extend {Γ = L.∅} {A = L.key} (λ ()) k

cut : I.Context Γ
cut = I.context Unit* (λ _ → environment Ports.standard)

-- An authored variable, its old environment, and the world's visible data
-- stay fixed. A map may still carry any loop of the anonymous interface.
Clock = Ports.standard ≡ Ports.standard

route : Clock → I.Map cut cut
route p = I.map L.idS (λ w → w) (λ w i → environment (p i))

same-syntax : (p q : Clock) → Path (L.Sub Γ Γ) (I.syntax-map (route p)) (I.syntax-map (route q))
same-syntax p q = refl

same-world : (p q : Clock) → I.on (route p) ≡ I.on (route q)
same-world p q = refl

Port : I.Family cut L.key
Port _ = H.Address

module AtPort = N.At {a = L.key} cut Port
module Move (p : Clock) = N.Substitution {a = L.key} (route p) Port

private
  written : L.Term Γ L.key
  written = L.var L.vz

at-port : Bool → AtPort.Normal
at-port bit = L.atomK (L.head L.vz) , λ _ → lift bit

same-normal-code : (p q : Clock) (b : Bool) →
  fst (Move.normal-substitute p (at-port b)) ≡ fst (Move.normal-substitute q (at-port b))
same-normal-code p q b = refl

raw-evidence : (p : Clock) → Bool → AtPort.Proof written
raw-evidence p b = snd (I.substitute {a = L.key} {A = Port} (route p) (AtPort.emit (at-port b)))

-- Substituting a variable contributes one reflexive segment before the
-- recorded clock. Removing it yields the exact reverse transport of a reply.
read-back : (p : Clock) (b : Bool) → lower (raw-evidence p b tt*) ≡ H.readReply p b b
read-back p b = cong (λ q → lower (subst H.Address (sym q) (lift b))) (sym (lUnit p))

swap-bit : (b : Bool) → lower (raw-evidence Ports.swap b tt*) ≡ not b
swap-bit b = read-back Ports.swap b ∙ H.reply-swapped b b

stationary-bit : (b : Bool) → lower (raw-evidence refl b tt*) ≡ b
stationary-bit b = read-back refl b ∙ H.reply-stationary b b

-- Equality of the complete normalized packages would imply equality of the
-- two replies before their common final normalization. Observing the bit at
-- the one world refutes that equality for either initial port.
swap-changes-normal : (b : Bool) →
  Move.normal-substitute Ports.swap (at-port b) ≡ Move.normal-substitute refl (at-port b) → ⊥
swap-changes-normal b eq = H.route-observable b b
  (sym (read-back Ports.swap b) ∙ cong (λ h → lower (h tt*)) raw-path ∙ read-back refl b)
  where
  raw-path = invEq (AtPort.same-source-path written (raw-evidence Ports.swap b) (raw-evidence refl b)) eq

module Compare {a : L.Ty} (A : I.Family cut a) (p q : Clock) =
  Action.Retracking {a = a} cut cut L.idS (λ w → w) (I.tracks (route p)) (I.tracks (route q)) A

module PortSwap (b : Bool) where
  private module R = Compare.At Port Ports.swap refl (at-port b)
  not-fixed : R.Fixed → ⊥
  not-fixed fix = swap-changes-normal b (invEq R.survival fix)

-- A family may depend on the world while ignoring the presented key. Then
-- the identical substitutions act identically on every normalized witness.
module KeyIndependent {a : L.Ty} (F : I.World cut → Type₁) where
  family : I.Family cut a
  family w _ = F w
  private module Carry (p : Clock) = N.Substitution {a = a} (route p) family

  all-routes-agree : (p q : Clock) (n : N.At.Normal {a = a} cut family) →
    Carry.normal-substitute p n ≡ Carry.normal-substitute q n
  all-routes-agree p q n = refl

  module FixedBy (p q : Clock) (n : N.At.Normal {a = a} cut family) where
    private module R = Compare.At {a = a} family p q n
    fixed : R.Fixed
    fixed = fst R.survival (all-routes-agree p q n)
