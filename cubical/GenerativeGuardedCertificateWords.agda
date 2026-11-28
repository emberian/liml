{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedCertificateWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe using (Maybe; nothing; just; just-inj; ¬nothing≡just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import GenerativeGuardedCertificate

Words = List ℕ

-- Prefix encoding; 5–8 distinguish all four domains of a handler.
-- The scanner works from the right, so it always recurses on a shorter
-- input even when both children have variable length.
private
  write : Code → Words → Words
  write done tail = 0 ∷ tail
  write equal tail = 1 ∷ tail
  write (split x y) tail = 2 ∷ write x (write y tail)
  write (pick false x) tail = 3 ∷ write x tail
  write (pick true x) tail = 4 ∷ write x tail
  write (cases nothing nothing) tail = 5 ∷ tail
  write (cases (just x) nothing) tail = 6 ∷ write x tail
  write (cases nothing (just y)) tail = 7 ∷ write y tail
  write (cases (just x) (just y)) tail = 8 ∷ write x (write y tail)

  Stack = List Code

  flatten : Stack → Words
  flatten [] = []
  flatten (x ∷ s) = write x (flatten s)

  apply : (n : ℕ) (s : Stack) → Maybe (Σ[ t ∈ Stack ] (flatten t ≡ n ∷ flatten s))
  apply 0 s = just (done ∷ s , refl)
  apply 1 s = just (equal ∷ s , refl)
  apply 2 (x ∷ y ∷ s) = just (split x y ∷ s , refl)
  apply 3 (x ∷ s) = just (pick false x ∷ s , refl)
  apply 4 (x ∷ s) = just (pick true x ∷ s , refl)
  apply 5 s = just (cases nothing nothing ∷ s , refl)
  apply 6 (x ∷ s) = just (cases (just x) nothing ∷ s , refl)
  apply 7 (y ∷ s) = just (cases nothing (just y) ∷ s , refl)
  apply 8 (x ∷ y ∷ s) = just (cases (just x) (just y) ∷ s , refl)
  apply _ _ = nothing

  step : ℕ → Maybe Stack → Maybe Stack
  step n (just s) = map-Maybe fst (apply n s)
  step n nothing = nothing

  scan : Words → Maybe Stack
  scan [] = just []
  scan (n ∷ ws) = step n (scan ws)

  complete : ∀ x {ws s} → scan ws ≡ just s → scan (write x ws) ≡ just (x ∷ s)
  complete done q = cong (step 0) q
  complete equal q = cong (step 1) q
  complete (split x y) {ws} q = cong (step 2) (complete x {write y ws} (complete y {ws} q))
  complete (pick false x) {ws} q = cong (step 3) (complete x {ws} q)
  complete (pick true x) {ws} q = cong (step 4) (complete x {ws} q)
  complete (cases nothing nothing) q = cong (step 5) q
  complete (cases (just x) nothing) {ws} q = cong (step 6) (complete x {ws} q)
  complete (cases nothing (just y)) {ws} q = cong (step 7) (complete y {ws} q)
  complete (cases (just x) (just y)) {ws} q = cong (step 8) (complete x {write y ws} (complete y {ws} q))

  Sound : Words → Maybe Stack → Type
  Sound ws state = ∀ {s} → state ≡ just s → flatten s ≡ ws

  step-sound : ∀ n ws state → Sound ws state → Sound (n ∷ ws) (step n state)
  step-sound n ws nothing rest q = rec (¬nothing≡just q)
  step-sound n ws (just s) rest {t} q with apply n s
  ... | nothing = rec (¬nothing≡just q)
  ... | just (u , p) = cong flatten (sym (just-inj u t q)) ∙ p ∙ cong (n ∷_) (rest refl)

  sound : ∀ ws → Sound ws (scan ws)
  sound [] {s} p = cong flatten (sym (just-inj [] s p))
  sound (n ∷ ws) = step-sound n ws (scan ws) (sound ws)

  finish : Maybe Stack → Maybe Code
  finish (just (z ∷ [])) = just z
  finish _ = nothing

send : Code → Words
send z = write z []

parse : Words → Maybe Code
parse ws = finish (scan ws)

round : (z : Code) → parse (send z) ≡ just z
round z = cong finish (complete z {[]} {[]} refl)

exact : ∀ ws {z} → parse ws ≡ just z → send z ≡ ws
exact ws {z} p = finish-sound (scan ws) (sound ws) p
  where
  finish-sound : ∀ state → Sound ws state → finish state ≡ just z → send z ≡ ws
  finish-sound nothing _ q = rec (¬nothing≡just q)
  finish-sound (just []) _ q = rec (¬nothing≡just q)
  finish-sound (just (x ∷ [])) h q = cong send (sym (just-inj x z q)) ∙ h refl
  finish-sound (just (x ∷ y ∷ s)) _ q = rec (¬nothing≡just q)

-- An issue is a single path ending at the precise unmet obligation.
issue : Issue → Words
issue wrong-shape = 0 ∷ []
issue different = 1 ∷ []
issue (unavailable false) = 2 ∷ []
issue (unavailable true) = 3 ∷ []
issue (missing-case false) = 4 ∷ []
issue (missing-case true) = 5 ∷ []
issue (in-left e) = 6 ∷ issue e
issue (in-right e) = 7 ∷ issue e
issue (in-pick false e) = 8 ∷ issue e
issue (in-pick true e) = 9 ∷ issue e
issue (in-case false e) = 10 ∷ issue e
issue (in-case true e) = 11 ∷ issue e
