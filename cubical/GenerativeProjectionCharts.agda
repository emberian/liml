{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeProjectionCharts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; fiber; invEq; invEquiv; secEq; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv; ≃-×; curryEquiv)
open import GenerativeProjectionLogic using (module Along)
import CarryComposition as Carry

private
  inverse-forward : ∀ {ℓ} {X Y : Type ℓ} (e : X ≃ Y) (x : X) → invEq (invEquiv e) x ≡ fst e x
  inverse-forward e x = sym (secEq e _) ∙ cong (fst e) (secEq (invEquiv e) x)

module Projection {ℓ} {Full Visible : Type ℓ} (f : Full → Visible) (R : Visible → Type ℓ)
  (e : (x : Visible) → fiber f x ≃ R x) where
  module Old = Along f R e

  -- The visible hypothesis can move outside the existential. Its value
  -- is carried along the exact path returned by the repair.
  frobenius : ∀ {l l′} (P : Visible → Type l) (Q : Full → Type l′) (y : Visible) →
    Old.some (λ x → Q x × P (f x)) y ≃ (Old.some Q y × P y)
  frobenius P Q y =
    Σ-cong-equiv-snd (λ r → ≃-× (idEquiv _) (pathToEquiv (cong P (snd (invEq (e y) r))))) ∙ₑ
    isoToEquiv (iso (λ { (r , q , p) → (r , q) , p }) (λ { ((r , q) , p) → r , q , p })
      (λ _ → refl) (λ _ → refl))

  -- An observer can change its indexing chart, including its clock,
  -- before querying the hidden source worlds.
  module Change {Z : Type ℓ} (view : Z → Visible) where
    Chart = Σ Z (λ z → R (view z))
    New : (z : Z) → fiber (fst {B = λ z → R (view z)}) z ≃ R (view z)
    New z = invEquiv (fiberProjEquiv Z (λ z → R (view z)) z)
    module Here = Along (fst {B = λ z → R (view z)}) (λ z → R (view z)) New
    run : Chart → Full
    run (z , r) = Old.restore (view z) r

    square : (c : Chart) → f (run c) ≡ view (fst c)
    square (z , r) = snd (invEq (e (view z)) r)

    private
      coordinate : (z : Z) (r : R (view z)) → run (Here.restore z r) ≡ Old.restore (view z) r
      coordinate z r = cong (λ q → run (fst q))
        (inverse-forward (fiberProjEquiv Z (λ z → R (view z)) z) r)

    some-change : ∀ {l} (Q : Full → Type l) (z : Z) → Here.some (λ c → Q (run c)) z ≃ Old.some Q (view z)
    some-change Q z = Σ-cong-equiv-snd (λ r → pathToEquiv (cong Q (coordinate z r)))

    every-change : ∀ {l} (Q : Full → Type l) (z : Z) → Here.every (λ c → Q (run c)) z ≃ Old.every Q (view z)
    every-change Q z = equivΠCod (λ r → pathToEquiv (cong Q (coordinate z r)))

  module Then {Outer : Type ℓ} (g : Visible → Outer) (S : Outer → Type ℓ)
    (d : (z : Outer) → fiber g z ≃ S z) where
    module Middle = Along g S d
    stages : Outer → Type ℓ
    stages z = Σ[ r ∈ S z ] R (Middle.restore z r)

    -- The middle-world choice changes which inner repairs are owed.
    backward : (z : Outer) → stages z ≃ fiber (λ x → g (f x)) z
    backward z = Σ-cong-equiv-snd (λ r → invEquiv (e (Middle.restore z r))) ∙ₑ
      Σ-cong-equiv-fst {B = λ p → fiber f (fst p)} (invEquiv (d z)) ∙ₑ
      invEquiv (Carry.carry-composition g f z)

    module Both = Along (λ x → g (f x)) stages (λ z → invEquiv (backward z))

    private
      outcome : (z : Outer) (p : stages z) →
        Both.restore z p ≡ Old.restore (Middle.restore z (fst p)) (snd p)
      outcome z p = cong fst (inverse-forward (backward z) p)

    some-compose : ∀ {l} (Q : Full → Type l) (z : Outer) →
      Both.some Q z ≃ Middle.some (Old.some Q) z
    some-compose Q z = Σ-cong-equiv-snd (λ p → pathToEquiv (cong Q (outcome z p))) ∙ₑ
      isoToEquiv (iso (λ { ((r , s) , q) → r , s , q }) (λ { (r , s , q) → (r , s) , q })
        (λ _ → refl) (λ _ → refl))

    every-compose : ∀ {l} (Q : Full → Type l) (z : Outer) →
      Both.every Q z ≃ Middle.every (Old.every Q) z
    every-compose Q z = equivΠCod (λ p → pathToEquiv (cong Q (outcome z p))) ∙ₑ curryEquiv
