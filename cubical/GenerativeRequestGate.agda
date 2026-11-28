{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestGate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Relation.Nullary using (Dec; no; yes)

data Status : Type where ready key-error permit-error destination-error callback-error : Status

-- A received warrant is checked only after the key is licensed; checking
-- the callback also needs a licensed destination under the reply binder.
module Gate (KeyOK WarrantOK DestinationOK CallbackOK Request : Type)
    (ask : KeyOK → WarrantOK → DestinationOK → CallbackOK → Request) where
  record Receipt : Type where
    constructor checked
    field
      checked-key : KeyOK
      checked-permit : WarrantOK
      checked-destination : DestinationOK
      checked-callback : CallbackOK

    request : Request
    request = ask checked-key checked-permit checked-destination checked-callback

  data Refusal : Type where
    bad-key : (KeyOK → ⊥) → Refusal
    bad-permit : KeyOK → (WarrantOK → ⊥) → Refusal
    bad-destination : KeyOK → WarrantOK → (DestinationOK → ⊥) → Refusal
    bad-callback : KeyOK → WarrantOK → DestinationOK → (CallbackOK → ⊥) → Refusal

  refutes : Refusal → Receipt → ⊥
  refutes (bad-key e) r = e (Receipt.checked-key r)
  refutes (bad-permit _ e) r = e (Receipt.checked-permit r)
  refutes (bad-destination _ _ e) r = e (Receipt.checked-destination r)
  refutes (bad-callback _ _ _ e) r = e (Receipt.checked-callback r)

  data Decision : Type where
    accept : Receipt → Decision
    refuse : Refusal → Decision

  admit : Dec KeyOK → (KeyOK → Dec WarrantOK) → (KeyOK → WarrantOK → Dec DestinationOK) →
    (KeyOK → WarrantOK → DestinationOK → Dec CallbackOK) → Decision
  admit (no e) _ _ _ = refuse (bad-key e)
  admit (yes k) warrant destination callback with warrant k
  ... | no e = refuse (bad-permit k e)
  ... | yes p with destination k p
  ...   | no e = refuse (bad-destination k p e)
  ...   | yes h with callback k p h
  ...     | no e = refuse (bad-callback k p h e)
  ...     | yes c = accept (checked k p h c)

  decision : Decision → Dec Receipt
  decision (accept r) = yes r
  decision (refuse e) = no (refutes e)

  grade : Decision → Status
  grade (accept _) = ready
  grade (refuse (bad-key _)) = key-error
  grade (refuse (bad-permit _ _)) = permit-error
  grade (refuse (bad-destination _ _ _)) = destination-error
  grade (refuse (bad-callback _ _ _ _)) = callback-error

  complete : (d : Decision) → Receipt → grade d ≡ ready
  complete (accept _) _ = refl
  complete (refuse e) r = rec (refutes e r)
