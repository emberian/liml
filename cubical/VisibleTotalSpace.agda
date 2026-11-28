{-# OPTIONS --cubical --safe --guardedness #-}
module VisibleTotalSpace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; secEq; equivΠCod; fiber)
open import Cubical.Foundations.Univalence using (pathToEquiv; uaη)
open import Cubical.Foundations.HLevels using (Π-contractDom)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; invIso)
open import Cubical.Functions.FunExtEquiv using (funExtDepEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Pushout.Flattening using (module FlatteningLemma)
import FiberGrowth

module Field {o n b v : Level} {Old : Type o} {New : Type n} {Boundary : Type b}
             (left : Boundary → Old) (right : Boundary → New)
             (View : Pushout left right → Type v) where
  Base = Pushout left right

  crossing : (b : Boundary) → View (inl (left b)) ≃ View (inr (right b))
  crossing b = pathToEquiv (cong View (push b))

  module F = FlatteningLemma left right (λ x → View (inl x)) (λ y → View (inr y)) crossing

  -- The chart presentation normalizes the given field on its gluing paths.
  -- Univalence supplies a square relative to both endpoints of every seam.
  chart-field : F.E ≡ View
  chart-field j (inl x) = View (inl x)
  chart-field j (inr y) = View (inr y)
  chart-field j (push b i) = uaη (cong View (push b)) j i

  -- The new seam has one incidence per (boundary point, visibility witness).
  -- Its right-hand leg carries that witness through the original field.
  VisibleCharts = Pushout F.Σf F.Σg

  project : VisibleCharts → Base
  project (inl (x , _)) = inl x
  project (inr (y , _)) = inr y
  project (push (b , _) i) = push b i

  assemble : VisibleCharts ≃ Σ Base View
  assemble = isoToEquiv (invIso F.FlattenIso.isom)
    ∙ₑ Σ-cong-equiv-snd (λ x → pathToEquiv (λ j → chart-field j x))

  assemble-over : (w : VisibleCharts) → fst (assemble .fst w) ≡ project w
  assemble-over (inl w) = refl
  assemble-over (inr w) = refl
  assemble-over (push w i) = refl

  flatten : Σ Base View ≃ VisibleCharts
  flatten = invEquiv assemble

  flatten-over : (t : Σ Base View) → project (flatten .fst t) ≡ t .fst
  flatten-over t = sym (assemble-over (flatten .fst t)) ∙ cong fst (secEq assemble t)

  module Repair {e : Level} (E : (x : Base) → View x → Type e) where
    module G = FiberGrowth.Growth left right (λ x → (u : View x) → E x u)

    VisibleSeams : G.Saved → G.Added → Type (ℓ-max b (ℓ-max v e))
    VisibleSeams old fresh =
      (b : Boundary) (u : View (inl (left b))) →
      PathP (λ i → E (push b i) (transport-filler (cong View (push b)) u i))
            (old (left b) u) (fresh (right b) (crossing b .fst u))

    -- A path between whole handlers is exactly a path for each visible input
    -- along its canonical lift. Alternative lifts with the same starting
    -- witness form a contractible type once the endpoint may vary.
    point-seam : (old : G.Saved) (fresh : G.Added) (b : Boundary) →
      PathP (λ i → (u : View (push b i)) → E (push b i) u)
            (old (left b)) (fresh (right b)) ≃
      ((u : View (inl (left b))) →
        PathP (λ i → E (push b i) (transport-filler (cong View (push b)) u i))
              (old (left b) u) (fresh (right b) (crossing b .fst u)))
    point-seam old fresh b =
      invEquiv (funExtDepEquiv {A = V} {B = λ i → E (push b i)}
                               {f = old (left b)} {g = fresh (right b)})
      ∙ₑ isoToEquiv (iso (λ h u t → h (t .snd))
                           (λ k {x₀} {x₁} p → k x₀ (x₁ , p))
                           (λ _ → refl) (λ _ → refl))
      ∙ₑ equivΠCod (λ u → Π-contractDom {B = Lifted u} (isContrSinglP V u))
      where
      V = λ i → View (push b i)
      Lifted : (u : V i0) → singlP V u → Type e
      Lifted u (w , p) = PathP (λ i → E (push b i) (p i))
                              (old (left b) u) (fresh (right b) w)

    point-seam-eval : (old : G.Saved) (fresh : G.Added) (b : Boundary)
      (h : PathP (λ i → (u : View (push b i)) → E (push b i) u)
                 (old (left b)) (fresh (right b))) (u : View (inl (left b))) →
      point-seam old fresh b .fst h u ≡
        (λ i → h i (transport-filler (cong View (push b)) u i))
    point-seam-eval old fresh b h u = refl

    exact : (old : G.Saved) →
      fiber G.restrict old ≃ Σ G.Added (VisibleSeams old)
    exact old = G.growth-obligations old
      ∙ₑ Σ-cong-equiv-snd (λ fresh → equivΠCod (point-seam old fresh))
