{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeItineraryHole where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*)
import ResidentProtocol as RP

-- A resident can park after fixing the routes and resume after another
-- vat supplies the matching path object. The expected type, command
-- result and destination all refer to the very same route.
module Hole {ℓ} (Merge Choice : Type ℓ) (Reply : Choice → Type ℓ)
  (parse : Merge ≃ Σ Choice Reply) where
  stop : Merge → Choice
  stop m = fst (fst parse m)

  exact : (c : Choice) → fiber stop c ≃ Reply c
  exact c = Σ-cong-equiv-fst {B = λ z → fst z ≡ c} parse
    ∙ₑ invEquiv (fiberProjEquiv Choice Reply c)

  data State : Type ℓ where
    parked : Choice → State
    resumed : Merge → State

  signature : RP.Signature ℓ ℓ ℓ
  signature .RP.Signature.World = State
  signature .RP.Signature.Command (parked _) = Unit*
  signature .RP.Signature.Command (resumed _) = ⊥*
  signature .RP.Signature.Answer (parked c) _ = Reply c
  signature .RP.Signature.Answer (resumed _) ()
  signature .RP.Signature.next (parked c) _ a = resumed (fst (invEq (exact c) a))
  signature .RP.Signature.next (resumed _) ()

  module P = RP.Protocol signature using (Program; Play; call; ret; end; value)

  module At (c : Choice) where
    Receipt : State → Type ℓ
    Receipt (parked _) = Unit*
    Receipt (resumed m) = stop m ≡ c

    -- The callback returns a proof about the actual resumed merge and
    -- the exact choice visible before the remote answer arrived.
    await : P.Program Receipt (parked c)
    await = P.call tt* λ r → P.ret (snd (invEq (exact c) r))

    plays : P.Play await ≃ fiber stop c
    plays = isoToEquiv (iso fst (λ r → r , tt*) (λ _ → refl) (λ _ → refl)) ∙ₑ invEquiv (exact c)

    endpoint : (receipt : P.Play await) → P.end await receipt ≡ resumed (fst (fst plays receipt))
    endpoint _ = refl

    returns : (receipt : P.Play await) → P.value await receipt ≡ snd (fst plays receipt)
    returns _ = refl
