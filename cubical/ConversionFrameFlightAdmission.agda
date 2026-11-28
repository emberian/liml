{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameFlightAdmission where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
import TicketCompilation as Ticket
import OpenImageSyntax as Wire
import ConversionFrameFlight as Flight
open Flight using (Word; port; code; Fact)

Address = ℕ × Bool

pack : Address → ℕ
pack (n , b) = Ticket.pack n b

next-pair : Address → Address
next-pair (n , b) = suc n , b

decode : ℕ → Address
decode zero = 0 , false
decode (suc zero) = 0 , true
decode (suc (suc n)) = next-pair (decode n)

next-packed : (a : Address) → pack (next-pair a) ≡ suc (suc (pack a))
next-packed (n , false) = refl
next-packed (n , true) = refl

decode-pack : (a : Address) → decode (pack a) ≡ a
decode-pack (zero , false) = refl
decode-pack (zero , true) = refl
decode-pack (suc n , false) = cong next-pair (decode-pack (n , false))
decode-pack (suc n , true) = cong next-pair (decode-pack (n , true))

pack-decode : (n : ℕ) → pack (decode n) ≡ n
pack-decode zero = refl
pack-decode (suc zero) = refl
pack-decode (suc (suc n)) = next-packed (decode n) ∙ cong (λ k → suc (suc k)) (pack-decode n)

tickets : Address ≃ ℕ
tickets = isoToEquiv (iso pack decode pack-decode decode-pack)

-- The natural operation acts on adjacent numbers, following rq_flip.
flip-packed : ℕ → ℕ
flip-packed zero = 1
flip-packed (suc zero) = 0
flip-packed (suc (suc n)) = suc (suc (flip-packed n))

flip-address : (n : ℕ) (b : Bool) → flip-packed (Ticket.pack n b) ≡ Ticket.pack n (port b (true ∷ []))
flip-address zero false = refl
flip-address zero true = refl
flip-address (suc n) false = cong (λ k → suc (suc k)) (flip-address n false)
flip-address (suc n) true  = cong (λ k → suc (suc k)) (flip-address n true)

move : Word → ℕ → ℕ
move path a with Flight.odd path
... | false = a
... | true = flip-packed a

move-pack : (w : Word) (n : ℕ) (b : Bool) → move w (Ticket.pack n b) ≡ Ticket.pack n (port b w)
move-pack w n b with Flight.odd w | b
... | false | false = refl
... | false | true = refl
... | true | false = flip-address n false
... | true | true = flip-address n true

record Dispatch : Type where
  constructor dispatch
  field
    offered : List ℕ
    warrants : Fact × Fact

record Exchange : Type where
  constructor exchange
  field
    issued : Dispatch
    returned : List ℕ
    replies : Fact × Fact

open Dispatch
open Exchange

-- This comparison starts with the same selected, well-typed branch as
-- ConversionFrameFlight. The arithmetic specification takes raw ticket
-- numbers and never decodes them. The source flight runs the typed
-- continuation and transports evidence in the actual two-port family.
module Selected (k : ℕ) (start : Bool) (pre post branch : Word) (vs : List ℕ) (eval : List ℕ → ℕ) where
  path = post ++ branch
  whole = pre ++ path
  src = Wire.bit (port start pre)
  dst = Wire.bit (port start whole)
  stamp = code whole

  raw-offer : ℕ → Dispatch
  raw-offer w = dispatch (k ∷ src ∷ dst ∷ stamp ∷ w ∷ move path w ∷ [])
                        ((src , k , w) , (dst , k , move path w))

  raw-return : ℕ → ℕ → Exchange
  raw-return w a = exchange (raw-offer w)
    (1 ∷ (offered (raw-offer w) ++ (pulled ∷ a ∷ eval (pulled ∷ w ∷ stamp ∷ src ∷ vs) ∷ [])))
    ((2 + src , k , pulled) , (2 + dst , k , a))
    where pulled = move path a

  module F (w : Address) = Flight.Flight k start pre post branch vs (fst w) (snd w) eval
  module R (w a : Address) = F.Return w (fst a) (snd a)

  source-offer : Address → Dispatch
  source-offer w = dispatch (F.offer w) (F.warrant-facts w)

  source-return : Address → Address → Exchange
  source-return w a = exchange (source-offer w) (R.receipt w a) (R.reply-facts w a)

  offer-path : (w : Address) → source-offer w ≡ raw-offer (pack w)
  offer-path w i .offered = k ∷ src ∷ dst ∷ stamp ∷ pack w ∷ step i ∷ []
    where step = F.forward-law w ∙ sym (move-pack path (fst w) (snd w))
  offer-path w i .warrants = (src , k , pack w) , (dst , k , step i)
    where step = F.forward-law w ∙ sym (move-pack path (fst w) (snd w))

  return-path : (w a : Address) → source-return w a ≡ raw-return (pack w) (pack a)
  return-path w a i .issued = offer-path w i
  return-path w a i .returned = 1 ∷ (offered (offer-path w i) ++
    (old i ∷ pack a ∷ eval (old i ∷ pack w ∷ stamp ∷ src ∷ vs) ∷ []))
    where old = R.backward-law w a ∙ sym (move-pack path (fst a) (snd a))
  return-path w a i .replies = (2 + src , k , old i) , (2 + dst , k , pack a)
    where old = R.backward-law w a ∙ sym (move-pack path (fst a) (snd a))

  -- An observer can ask for a fiber over a particular offer or return,
  -- carry policy evidence at several cuts, and attach an arbitrary
  -- proof-relevant postcondition. The maps preserve that entire fiber.
  offers : ∀ {ℓ} (Accept : Dispatch → Type ℓ) →
    (Σ[ w ∈ Address ] Accept (source-offer w)) ≃ (Σ[ w ∈ ℕ ] Accept (raw-offer w))
  offers Accept = Σ-cong-equiv tickets (λ w → pathToEquiv (cong Accept (offer-path w)))

  exchanges : ∀ {ℓ} (Accept : Exchange → Type ℓ) →
    (Σ[ w ∈ Address ] Σ[ a ∈ Address ] Accept (source-return w a)) ≃
    (Σ[ w ∈ ℕ ] Σ[ a ∈ ℕ ] Accept (raw-return w a))
  exchanges Accept = Σ-cong-equiv tickets λ w →
    Σ-cong-equiv tickets (λ a → pathToEquiv (cong Accept (return-path w a)))

  at-raw-tickets : ∀ {ℓ} (Accept : Exchange → Type ℓ) (w a : ℕ) →
    Accept (source-return (decode w) (decode a)) ≃ Accept (raw-return w a)
  at-raw-tickets Accept w a = pathToEquiv (cong Accept (return-path (decode w) (decode a)
    ∙ cong₂ raw-return (pack-decode w) (pack-decode a)))

-- Lists supplied for key literals and for the source, callback and type
-- manifest are exactly the other demands of the selected branch; these
-- parameters allow its source checker to supply them. Proofs for repeated
-- demands are kept at their individual occurrences.
All : ∀ {ℓ} → (Fact → Type ℓ) → List Fact → Type ℓ
All E [] = Unit*
All E (f ∷ fs) = E f × All E fs

Both : ∀ {ℓ} → (Fact → Type ℓ) → Fact × Fact → Type ℓ
Both E (x , y) = E x × E y

module Cuts {o n : Level} (Old : Fact → Type o) (Now : Fact → Type n)
            (key-facts return-facts : List Fact) where
  Issue : Dispatch → Type o
  Issue d = All Old key-facts × Both Old (warrants d)

  Receive : Exchange → Type n
  Receive d = All Now return-facts × Both Now (warrants (issued d)) × Both Now (replies d)

  Outbound : List ℕ → Dispatch → Type o
  Outbound offer d = (offered d ≡ offer) × Issue d

  -- A certificate issued yesterday supplies neither of today's warrants.
  -- The callback's postcondition can use the specific policy proofs,
  -- including distinct proofs of the same fact at successive cuts.
  Admitted : ∀ {p} → List ℕ → List ℕ →
    ((d : Exchange) → Issue (issued d) → Receive d → Type p) → Exchange → Type (ℓ-max o (ℓ-max n p))
  Admitted offer value Post d = (offered (issued d) ≡ offer) × (returned d ≡ value) ×
    (Σ[ past ∈ Issue (issued d) ] Σ[ now ∈ Receive d ] Post d past now)

  revoked : ∀ {p} {d offer value} {Post : (r : Exchange) → Issue (issued r) → Receive r → Type p} →
    (Both Now (warrants (issued d)) → ⊥) → Admitted offer value Post d → ⊥
  revoked veto (_ , _ , _ , (_ , permits , _) , _) = veto permits

-- Exchanged regression packet shared with the witnessed HOL/CakeML worker.
-- Its checked callback returns the pulled ticket at the head of the environment.
module SharedFixture where
  head : List ℕ → ℕ
  head [] = 0
  head (n ∷ _) = n

  module E = Selected 13 false [] [] (true ∷ []) (12 ∷ []) head

  sent = 13 ∷ 0 ∷ 1 ∷ 3 ∷ 100 ∷ 101 ∷ []
  value = 1 ∷ 13 ∷ 0 ∷ 1 ∷ 3 ∷ 100 ∷ 101 ∷ 42 ∷ 43 ∷ 42 ∷ []

  offer : offered (E.source-offer (50 , false)) ≡ sent
  offer = cong offered (E.offer-path (50 , false))

  receipt : returned (E.source-return (50 , false) (21 , true)) ≡ value
  receipt = cong returned (E.return-path (50 , false) (21 , true))

  needed : replies (E.source-return (50 , false) (21 , true)) ≡ ((2 , 13 , 42) , (3 , 13 , 43))
  needed = cong replies (E.return-path (50 , false) (21 , true))

  Holds : Bool → Type
  Holds true = Unit
  Holds false = ⊥

  Permits : Fact → Type
  Permits (0 , k , t) = Holds ((k == 13) and (t == 100))
  Permits (1 , k , t) = Holds ((k == 13) and (t == 101))
  Permits _ = ⊥

  issued-permits : Both Permits (warrants (E.raw-offer 100))
  issued-permits = tt , tt

  missing-source : Permits (fst (replies (E.raw-return 100 43))) → ⊥
  missing-source x = x

  missing-destination : Permits (snd (replies (E.raw-return 100 43))) → ⊥
  missing-destination x = x

  Answers : Fact → Type
  Answers (2 , k , t) = Holds ((k == 13) and (t == 42))
  Answers (3 , k , t) = Holds ((k == 13) and (t == 43))
  Answers _ = ⊥

  Extended : Fact → Type
  Extended f = Permits f ⊎ Answers f

  module ExtendedCuts = Cuts Permits Extended [] []
  module RevokedCuts = Cuts Permits Answers [] []

  -- The source frame accepts the donation made after dispatch.
  Accepted = ExtendedCuts.Admitted sent value (λ _ _ _ → Unit)

  complete : Accepted (E.source-return (50 , false) (21 , true))
  complete = invEq (E.at-raw-tickets Accepted 100 43)
    (refl , refl , (tt* , issued-permits) , (tt* , (inl tt , inl tt) , (inr tt , inr tt)) , tt)

  -- A cut containing precisely the two valid replies has lost the two
  -- permits. Even with the identical wire bytes it cannot resume.
  LostPermits = RevokedCuts.Admitted sent value (λ _ _ _ → Unit)

  rejected : LostPermits (E.source-return (50 , false) (21 , true)) → ⊥
  rejected h = RevokedCuts.revoked {d = E.raw-return 100 43} {Post = λ _ _ _ → Unit}
    fst (E.at-raw-tickets LostPermits 100 43 .fst h)
