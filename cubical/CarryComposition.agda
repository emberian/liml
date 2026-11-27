{-# OPTIONS --cubical --safe --guardedness #-}
module CarryComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv.Base using (fiber; _≃_)
open import Cubical.Foundations.GroupoidLaws using (lUnit; symDistr)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (subst⁻; substComposite)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)

-- Poernomo v3 §3.4: a carry over r ending at a is the homotopy fiber of r at a.
-- A, B, C need not be sets. For staged carries the intermediate point,
-- the later point, and both identifying paths are data.
module _ {ℓA ℓB ℓC : Level} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
         (r : B → A) (s : C → B) (a : A) where

  Staged : Type (ℓ-max ℓA (ℓ-max ℓB ℓC))
  Staged = Σ[ early ∈ fiber r a ] fiber s (fst early)

  factor : fiber (r ∘ s) a → Staged
  factor (c , p) = (s c , p) , (c , refl)

  compose : Staged → fiber (r ∘ s) a
  compose ((b , p) , (c , q)) = c , cong r q ∙ p

  -- The left-unit path removes refl from the composite certificate.
  compose-factor : (w : fiber (r ∘ s) a) → compose (factor w) ≡ w
  compose-factor (c , p) i = c , lUnit p (~ i)

  -- Slide the chosen intermediate point along q, from s c to b.
  -- The filler shortens the early path as the later path grows.
  factor-compose : (w : Staged) → factor (compose w) ≡ w
  factor-compose ((b , p) , (c , q)) i =
    (q i , compPath-filler' (cong r q) p (~ i)) , (c , λ j → q (i ∧ j))

  carry-composition : fiber (r ∘ s) a ≃ Staged
  carry-composition = isoToEquiv (iso factor compose factor-compose compose-factor)

  -- To carry x forward in time, transport against the restriction path.
  carry-use-compose : ∀ {ℓF} (F : A → Type ℓF) {b : B} {c : C}
                      (p : r b ≡ a) (q : s c ≡ b) (x : F a)
    → subst⁻ F (cong r q ∙ p) x ≡ subst⁻ (F ∘ r) q (subst⁻ F p x)
  carry-use-compose F p q x =
    cong (λ h → subst F h x) (symDistr (cong r q) p)
    ∙ substComposite F (sym p) (sym (cong r q)) x

-- The run remains explicit, including any higher equalities between runs.
-- Its intermediate and final state spaces and both restrictions may depend on it.
module _ {ℓR ℓA ℓB ℓC : Level} {Run : Type ℓR} {A : Type ℓA}
         {B : Run → Type ℓB} {C : Run → Type ℓC}
         (r : (u : Run) → B u → A) (s : (u : Run) → C u → B u) (a : A) where

  carry-over-runs :
    (Σ[ u ∈ Run ] fiber (r u ∘ s u) a) ≃
    (Σ[ u ∈ Run ] Σ[ early ∈ fiber (r u) a ] fiber (s u) (fst early))
  carry-over-runs = Σ-cong-equiv-snd (λ u → carry-composition (r u) (s u) a)
