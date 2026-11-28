{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageMachine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×; isContrΣ)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; isOfHLevelMaybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import EditedFrontier
open import OpenImageSyntax

-- Observable outcomes of driving an already loaded pair of PCs. Refusal
-- to load a stale prefix occurs earlier in OpenImageReplay.
data Outcome : Type where
  bad : Outcome
  parked : ℕ → ℕ → Outcome
  yielded : ℕ → Outcome
  value : ℕ → ℕ → Outcome
  wrote : ℕ → ℕ → ℕ → Outcome
  denied : ℕ → ℕ → Outcome

-- Each vat owns a current profile. Its proof of a reply retains both the
-- returned word and its clock mark. A fixed fact table instantiates the
-- native profile; the signature also permits views indexed by the tape.
module At (facts : Tape → ℕ → Maybe Reply) (grant : Tape → ℕ → Bool) where
  Admitted : Tape → ℕ → Type
  Admitted t q = Σ[ v ∈ Reply ] facts t q ≡ just v

  same-answer : ∀ {t q} → isProp (Admitted t q)
  same-answer (v , p) (w , h) =
    Σ≡Prop (λ _ → isOfHLevelMaybe 0 (isSet× isSetℕ isSetBool) _ _)
           (just-inj v w (sym p ∙ h))

  service : RP.Signature ℓ-zero ℓ-zero ℓ-zero
  RP.Signature.World service = Tape
  RP.Signature.Command service _ = ℕ
  RP.Signature.Answer service = Admitted
  RP.Signature.next service t q a = recordEvent t q (fst a)
  module P = RP.Protocol service
  module E = EditedFrontier.At service

  data Turn (t : Tape) : Type where
    at : Outcome → Turn t
    move : (q : ℕ) → List (ℕ × ℕ) → ℕ → Admitted t q → Turn t

  lookup-turn : (t : Tape) (pc q : ℕ) (arms : List (ℕ × ℕ)) (fallback : ℕ)
                (found : Maybe Reply) → facts t q ≡ found → Turn t
  lookup-turn t pc q arms fallback nothing h = at (parked pc q)
  lookup-turn t pc q arms fallback (just v) h = move q arms fallback (v , h)

  step : Code → ℕ → (t : Tape) → Turn t
  step code pc t with atPC code pc
  ... | nothing = at bad
  ... | just (stop b g c) = at (value pc (evaluate b g c t))
  ... | just (ask q arms fallback) = lookup-turn t pc q arms fallback (facts t q) refl
  ... | just (put gr b g c) with grant t gr
  ...   | true = at (wrote pc gr (evaluate b g c t))
  ...   | false = at (denied pc gr)

  returns : Tape → Type
  returns _ = Outcome

  module Running (code : Code) where
    -- These two evaluators share instruction decoding. drive is the
    -- deterministic first-order worker loop. expand emits a resident
    -- request and accepts any actual admissible answer in its continuation.
    drive : ℕ → ℕ → Tape → Tape × Outcome
    drive zero pc t with step code pc t
    ... | at out = t , out
    ... | move q arms def a = t , yielded pc
    drive (suc n) pc t with step code pc t
    ... | at out = t , out
    ... | move q arms def a = drive n (dispatch (fst (fst a)) arms def) (recordEvent t q (fst a))

    expand : ℕ → ℕ → (t : Tape) → P.Program returns t
    expand zero pc t with step code pc t
    ... | at out = P.ret out
    ... | move q arms def a = P.ret (yielded pc)
    expand (suc n) pc t with step code pc t
    ... | at out = P.ret out
    ... | move q arms def found = P.call q
      (λ a → expand n (dispatch (fst (fst a)) arms def) (recordEvent t q (fst a)))

    execution : (n pc : ℕ) (t : Tape) → Σ[ u ∈ P.Play (expand n pc t) ]
                E.C.readAt (expand n pc t) u ≡ drive n pc t
    execution zero pc t with step code pc t
    ... | at out = tt* , refl
    ... | move q arms def found = tt* , refl
    execution (suc n) pc t with step code pc t
    ... | at out = tt* , refl
    ... | move q arms def found =
      let u , h = execution n (dispatch (fst (fst found)) arms def) (recordEvent t q (fst found))
      in (found , u) , h

    unique : (n pc : ℕ) (t : Tape) → isContr (P.Play (expand n pc t))
    unique zero pc t with step code pc t
    ... | at out = tt* , λ _ → refl
    ... | move q arms def found = tt* , λ _ → refl
    unique (suc n) pc t with step code pc t
    ... | at out = tt* , λ _ → refl
    ... | move q arms def found = isContrΣ (found , same-answer {t} {q} found)
      (λ a → unique n (dispatch (fst (fst a)) arms def) (recordEvent t q (fst a)))

    faithful : (n pc : ℕ) (t : Tape) (u : P.Play (expand n pc t)) →
               E.C.readAt (expand n pc t) u ≡ drive n pc t
    faithful n pc t u =
      cong (E.C.readAt (expand n pc t))
           (sym (snd witness u) ∙ snd witness (fst actual)) ∙ snd actual
      where
      witness = unique n pc t
      actual = execution n pc t

module Table (facts : Tape) (grants : List ℕ) =
  At (λ _ q → findKey q facts) (λ _ g → hasGrant g grants)
