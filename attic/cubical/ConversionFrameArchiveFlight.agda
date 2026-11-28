{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameArchiveFlight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; _≃_; invEq; invEquiv; equiv-proof)
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _·_; doubleℕ; +-zero; +-suc; ·-comm; snotz; znots)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; true≢false; isSetBool)
open import Cubical.Data.List.Base using ([]; _∷_; _++_)
open import Cubical.Data.List.Properties using (isOfHLevelList; cons-inj₂; cons-inj₁; ¬cons≡nil; ¬nil≡cons)
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import ConversionFrameArchive
import ConversionFrameFlightAdmission as Packed
import ConversionFrameFlight as Flight
import TwoPort as Port

open Flight using (Word; physical; code)
Edge = Port.standard ≡ Port.standard

physical-append : (a b : Word) → physical (a ++ b) ≡ physical a ∙ physical b
physical-append [] b = lUnit (physical b)
physical-append (false ∷ a) b = physical-append a b
physical-append (true ∷ a) b = cong (Port.swap ∙_) (physical-append a b)
  ∙ assoc Port.swap (physical a) (physical b)

private
  double-mul : (n : ℕ) → n · 2 ≡ doubleℕ n
  double-mul zero = refl
  double-mul (suc n) = cong (λ x → suc (suc x)) (double-mul n)

  even : (n : ℕ) → 2 · n ≡ doubleℕ n
  even n = ·-comm 2 n ∙ double-mul n

code-letter : (b : Bool) (xs : Word) → code (b ∷ xs) ≡ Packed.pack (code xs , b)
code-letter false xs = +-zero (2 · code xs) ∙ even (code xs)
code-letter true xs = +-suc (2 · code xs) 0 ∙ cong suc (+-zero (2 · code xs) ∙ even (code xs))

decode-letter : (b : Bool) (xs : Word) → Packed.decode (code (b ∷ xs)) ≡ (code xs , b)
decode-letter b xs = cong Packed.decode (code-letter b xs) ∙ Packed.decode-pack (code xs , b)

positive : (xs : Word) → code xs ≡ 0 → ⊥
positive [] = snotz
positive (b ∷ xs) eq = positive xs (sym (cong fst (decode-letter b xs)) ∙ cong (λ n → fst (Packed.decode n)) eq)

nonempty-code : (b : Bool) (xs : Word) → code (b ∷ xs) ≡ 1 → ⊥
nonempty-code b xs eq = positive xs (sym (cong fst (decode-letter b xs)) ∙ cong (λ n → fst (Packed.decode n)) eq)

faithful : (xs ys : Word) → code xs ≡ code ys → xs ≡ ys
faithful [] [] eq = refl
faithful [] (c ∷ ys) eq = Empty.rec (nonempty-code c ys (sym eq))
faithful (b ∷ xs) [] eq = Empty.rec (nonempty-code b xs eq)
faithful (b ∷ xs) (c ∷ ys) eq = cong₂ _∷_ (cong snd parts) (faithful xs ys (cong fst parts))
  where parts = sym (decode-letter b xs) ∙ cong Packed.decode eq ∙ decode-letter c ys

-- Read the head from the least significant bit. Both zero and the stop
-- sentinel one lack a letter. Thus an idle consumes a real position.
private
  positive-head : Packed.Address → Maybe Packed.Address
  positive-head (zero , _) = nothing
  positive-head (suc n , b) = just (suc n , b)

  positive-head-law : (n : ℕ) (b : Bool) → (n ≡ 0 → ⊥) → positive-head (n , b) ≡ just (n , b)
  positive-head-law zero _ h = Empty.rec (h refl)
  positive-head-law (suc n) b _ = refl

  bit? : (a b : Bool) → Dec (a ≡ b)
  bit? false false = yes refl
  bit? true true = yes refl
  bit? false true = no false≢true
  bit? true false = no true≢false

  if-equal : ∀ {b c : Bool} → Dec (b ≡ c) → Maybe ℕ → Maybe ℕ
  if-equal (yes _) result = result
  if-equal (no _) _ = nothing

  consume : Bool → (ℕ → Maybe ℕ) → Maybe Packed.Address → Maybe ℕ
  consume _ _ nothing = nothing
  consume b check (just (n , c)) = if-equal (bit? b c) (check n)

  peek-cons : (b : Bool) (xs : Word) → positive-head (Packed.decode (code (b ∷ xs))) ≡ just (code xs , b)
  peek-cons b xs = cong positive-head (decode-letter b xs) ∙ positive-head-law (code xs) b (positive xs)

  end-stamp : ℕ → Maybe ℕ
  end-stamp zero = nothing
  end-stamp (suc n) = just (suc n)

  end-law : (n : ℕ) → (n ≡ 0 → ⊥) → end-stamp n ≡ just n
  end-law zero h = Empty.rec (h refl)
  end-law (suc _) _ = refl

strip : Word → ℕ → Maybe ℕ
strip [] n = end-stamp n
strip (b ∷ xs) n = consume b (strip xs) (positive-head (Packed.decode n))

strip-cons : (b c : Bool) (prefix whole : Word) →
  strip (b ∷ prefix) (code (c ∷ whole)) ≡ if-equal (bit? b c) (strip prefix (code whole))
strip-cons b c prefix whole = cong (consume b (strip prefix)) (peek-cons c whole)

strip-append : (prefix suffix : Word) → strip prefix (code (prefix ++ suffix)) ≡ just (code suffix)
strip-append [] suffix = end-law (code suffix) (positive suffix)
strip-append (false ∷ pre) rest = strip-cons false false pre (pre ++ rest) ∙ strip-append pre rest
strip-append (true ∷ pre) rest = strip-cons true true pre (pre ++ rest) ∙ strip-append pre rest

-- Success produces the literal suffix and its equality to the archived
-- stamp. The checker consumes only the prefix length and the numeral.
raw-witness : (prefix whole : Word) (n : ℕ) → strip prefix (code whole) ≡ just n →
  Σ[ rest ∈ Word ] ((prefix ++ rest ≡ whole) × (code rest ≡ n))
raw-witness [] whole n h = whole , refl , just-inj _ _ (sym (end-law (code whole) (positive whole)) ∙ h)
raw-witness (b ∷ pre) [] n h = Empty.rec (¬nothing≡just h)
raw-witness (b ∷ pre) (c ∷ whole) n h = matching (bit? b c) (sym (strip-cons b c pre whole) ∙ h)
  where
  matching : (bc : Dec (b ≡ c)) → if-equal bc (strip pre (code whole)) ≡ just n →
    Σ[ rest ∈ Word ] (((b ∷ pre) ++ rest ≡ c ∷ whole) × (code rest ≡ n))
  matching (no _) eq = Empty.rec (¬nothing≡just eq)
  matching (yes path) eq with raw-witness pre whole n eq
  ... | rest , tail , stamp = rest , cong₂ _∷_ path tail , stamp

exact-suffix : (prefix whole suffix : Word) → strip prefix (code whole) ≡ just (code suffix) →
               prefix ++ suffix ≡ whole
exact-suffix p w t h with raw-witness p w (code t) h
... | rest , fits , same = cong (p ++_) (sym (faithful rest t same)) ∙ fits

Factor : Word → Word → Type
Factor pre = fiber (pre ++_)

private
  cancel : (pre : Word) {a b : Word} → pre ++ a ≡ pre ++ b → a ≡ b
  cancel [] eq = eq
  cancel (_ ∷ pre) eq = cancel pre (cons-inj₂ eq)

unique-factor : (pre whole : Word) → isProp (Factor pre whole)
unique-factor pre whole (a , x) (b , y) = Σ≡Prop (λ _ → isOfHLevelList 0 isSetBool _ _)
                                           (cancel pre (x ∙ sym y))

factor? : (pre whole : Word) → Dec (Factor pre whole)
factor? pre whole = decide (strip pre (code whole)) refl
  where
  decide : (r : Maybe ℕ) → strip pre (code whole) ≡ r → Dec (Factor pre whole)
  decide nothing eq = no λ { (rest , matches) → ¬nothing≡just
    (sym eq ∙ cong (λ w → strip pre (code w)) (sym matches) ∙ strip-append pre rest) }
  decide (just n) eq with raw-witness pre whole n eq
  ... | rest , matches , _ = yes (rest , matches)

module Pinned (pre : Word) (p : Edge) where
  module R = ConversionFrameArchive.Recorded (pre ++_) physical physical
               (compPathlEquiv (physical pre)) (physical-append pre) p
  Whole = fiber physical (physical pre ∙ p)

  regraft? : (whole : Whole) → Dec (fiber R.merge whole)
  regraft? whole with factor? pre (fst whole)
  ... | yes suffix = yes (invEq (R.split whole) suffix)
  ... | no missing = no (λ joint → missing (R.split whole .fst joint))

  unique-regraft : (whole : Whole) → isProp (fiber R.merge whole)
  unique-regraft whole = isOfHLevelRespectEquiv 1 (invEquiv (R.split whole)) (unique-factor pre (fst whole))

  -- With the raw decomposition pinned, this includes *all* the ways to
  -- recover the dependent geometric comparison and its compatibility square.
  certificate : (whole : Whole) (choice : Factor pre (fst whole)) →
    isContr (fiber (R.split whole .fst) choice)
  certificate whole = equiv-proof (R.split whole .snd)

idle : Word
idle = false ∷ []

same-edge : physical idle ≡ physical []
same-edge = refl

-- All measurements of physical transport agree whenever the recorded
-- numerals agree, including higher-valued measurements of the edge.
physical-observation : ∀ {ℓ} {A : Type ℓ} (inspect : Edge → A) (u v : Word) →
  code u ≡ code v → inspect (physical u) ≡ inspect (physical v)
physical-observation inspect u v h = cong (λ t → inspect (physical t)) (faithful u v h)

different-stamps : code idle ≡ code [] → ⊥
different-stamps = nonempty-code false []

-- Any observer of the bare geometric edge must respect path equality.
-- A logger agreeing with every native code would distinguish refl from itself.
no-edge-logger : (read : Edge → ℕ) → ((w : Word) → read (physical w) ≡ code w) → ⊥
no-edge-logger read agrees = different-stamps (sym (agrees idle) ∙ cong read same-edge ∙ agrees [])

module Held = Pinned idle refl

-- The complete archived physical path, including its witness, exists at
-- these endpoints. Reopening it under a recorded idle is nevertheless impossible.
geometrically-valid : Held.Whole
geometrically-valid = [] , lUnit refl

idle-rejected : fiber Held.R.merge geometrically-valid → ⊥
idle-rejected joint = ¬cons≡nil (snd (Held.R.split geometrically-valid .fst joint))
