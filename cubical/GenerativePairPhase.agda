{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairPhase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; retEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; 0≢1-ℤ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.S1 using (S¹; base; loop; winding; isConnectedS¹; Iso-basedΩS¹-ℤ)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestGate as Gate
import GenerativePairWorlds as Worlds
import GenerativePairGrowth as Growth

-- An already issued key and its warrant are repacked together. The new
-- declaration asks for a warrant for an independently visible address.
T = G.snoc G.root G.name
A : G.Ty (L.∅ L.▻ L.key) L.key
A = G.name
B : G.Ty (L.∅ L.▻ L.key L.▻ L.key) L.ticket
B = G.reply (L.var L.vz)
C : G.Ty (L.∅ L.▻ L.key L.▻ (L.key L.⊗ L.ticket)) L.ticket
C = G.reply (L.var (L.vs L.vz))

private
  V = G.snocV G.rootV G.nameF
  issued : G.Form (G.snoc T A) B
  issued = G.replyF (G.var L.vz)
  module Move = Growth.Over.Add T A B V G.nameF issued C (G.replyF (G.var (L.vs L.vz)))
    using (module Packet)

call : Raw.Operands (L.∅ L.▻ L.key L.▻ L.key L.▻ L.ticket)
call = Raw.frame (N.varC (L.vs L.vz)) (N.varC L.vz) (N.varC (L.vs (L.vs L.vz))) (N.varC L.vz)

module Moved = Move.Packet call using (module Old; module New; same-obligation)
admitted : Moved.New.grade Moved.New.receive ≡ Gate.ready
admitted = sym Moved.same-obligation ∙ refl

Evidence : Bool → Type
Evidence false = ⊥
Evidence true = S¹

private
  module P = Worlds.Model.Over Bool Unit (λ k _ → Evidence k) T A B using (pack)
module X = Growth.Model.Add Bool Unit (λ k _ → Evidence k) T A B C
    using (Visible; Full; Payment; extensions; project; module Predicate)

old : Bool → X.Visible
old address = ((tt* , address , tt*) , true , tt*) , tt , base

no-lift : fiber X.project (old false) → ⊥
no-lift x = snd (fst (X.extensions (old false)) x)

repairs : fiber X.project (old true) ≃ S¹
repairs = X.extensions (old true) ∙ₑ isoToEquiv (iso snd (λ z → tt , z) (λ _ → refl) (λ _ → refl))

-- A fixed old world now has a whole circle of distinct phase histories.
repair-loops : (r : fiber X.project (old true)) → (r ≡ r) ≃ ℤ
repair-loops r = congEquiv repairs ∙ₑ isoToEquiv (Iso-basedΩS¹-ℤ (fst repairs r))

private
  read : (b : Bool) → Evidence b → S¹
  read false ()
  read true z = z

phase : X.Full → S¹
phase (((u , b , p) , pair , witnesses) , x , receipt) = read b receipt

-- A continuation asks for an actual path from the reference reading to
-- the newly issued warrant's phase.
Observation : X.Full → Type
Observation x = base ≡ phase x

with-phase : S¹ → X.Full
with-phase z = P.pack (old true) , tt , z

private
  payment : S¹ → X.Payment (old true)
  payment z = fst (X.extensions (old true)) (with-phase z , refl)

  restored : (z : S¹) → X.Predicate.restore (old true) (payment z) ≡ with-phase z
  restored z = cong fst (retEq (X.extensions (old true)) (with-phase z , refl))

some : X.Predicate.some Observation (old true)
some = payment base , subst Observation (sym (restored base)) refl

locally-inhabited : X.Predicate.every (λ x → ∥ Observation x ∥₁) (old true)
locally-inhabited r = isConnectedS¹ (phase (X.Predicate.restore (old true) r))

-- Choosing coherent paths for every new reading would contract the
-- circle. Its distinct zero and unit windings refute such a continuation.
no-coherent-section : X.Predicate.every Observation (old true) → ⊥
no-coherent-section section = 0≢1-ℤ (cong winding (isProp→isSet (isContr→isProp (base , paths)) base base refl loop))
  where
  paths : (z : S¹) → base ≡ z
  paths z = subst Observation (restored z) (section (payment z))
