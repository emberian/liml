{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWorldSquare where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; secEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import GenerativeMaskDescent using (Pullback; module Reconcile)
import GenerativeDependentPullback

-- A square specifies how two real branch worlds see a shared world.
-- The forward direction of glue computes both views of a union world.
record Square {ℓ} (U W E C : Type ℓ) : Type ℓ where
  constructor square
  field
    left : W → C
    right : E → C
    glue : U ≃ Pullback left right
  west : U → W
  west u = fst (fst (fst glue u))
  east : U → E
  east u = snd (fst (fst glue u))
  track : (u : U) → left (west u) ≡ right (east u)
  track u = snd (fst glue u)
open Square public

module Extend {ℓ} {U W E C : Type ℓ} (s : Square U W E C) (V : Type ℓ) where
  private
    module Core = GenerativeDependentPullback.Square (left s) (right s) (glue s)
      using (west-only; east-only; shared; retain; on-west; on-east)

  Grant : ∀ {A : Type ℓ} → (A → V → Type ℓ) → A → Type ℓ
  Grant P a = Σ V (P a)

  west-only : (PU : U → V → Type ℓ) (PW : W → V → Type ℓ) →
    ((u : U) (x : V) → PU u x ≃ PW (west s u) x) →
    Square (Σ U (Grant PU)) (Σ W (Grant PW)) E C
  west-only PU PW uw = square (λ wh → left s (fst wh)) (right s)
    (Σ-cong-equiv-snd (λ u → Σ-cong-equiv-snd (uw u)) ∙ₑ Core.west-only (Grant PW))

  east-only : (PU : U → V → Type ℓ) (PE : E → V → Type ℓ) →
    ((u : U) (x : V) → PU u x ≃ PE (east s u) x) →
    Square (Σ U (Grant PU)) W (Σ E (Grant PE)) C
  east-only PU PE ue = square (left s) (λ eh → right s (fst eh))
    (Σ-cong-equiv-snd (λ u → Σ-cong-equiv-snd (ue u)) ∙ₑ Core.east-only (Grant PE))

  module Shared (PU : U → V → Type ℓ) (PW : W → V → Type ℓ)
    (PE : E → V → Type ℓ) (PC : C → V → Type ℓ)
    (uw : (u : U) (x : V) → PU u x ≃ PW (west s u) x)
    (wc : (w : W) (x : V) → PW w x ≃ PC (left s w) x)
    (ec : (e : E) (x : V) → PE e x ≃ PC (right s e) x) where
    to-left : Σ W (Grant PW) → Σ C (Grant PC)
    to-left (w , x , h) = left s w , x , fst (wc w x) h

    to-right : Σ E (Grant PE) → Σ C (Grant PC)
    to-right (e , x , h) = right s e , x , fst (ec e x) h

    private
      H = Grant PC
      WestChart : W → Type ℓ
      WestChart w = H (left s w)
      EastChart : E → Type ℓ
      EastChart e = H (right s e)
      Src = (Σ W WestChart) × (Σ E EastChart)
      Dst = (Σ W (Grant PW)) × (Σ E (Grant PE))
      α = Core.on-west H
      β = Core.on-east H

      -- Convert in the direction of the actual receiving vat at fixed
      -- raw value. An inverse equivalence of witnesses never rewrites
      -- the preceding prefix or the newest raw slot.
      read-west : Σ W WestChart ≃ Σ W (Grant PW)
      read-west = Σ-cong-equiv-snd (λ w → Σ-cong-equiv-snd (λ x → invEquiv (wc w x)))

      read-east : Σ E EastChart ≃ Σ E (Grant PE)
      read-east = Σ-cong-equiv-snd (λ e → Σ-cong-equiv-snd (λ x → invEquiv (ec e x)))

      read-both : Src ≃ Dst
      read-both = ≃-× read-west read-east

      -- Comparing grants in coordinates lets us change their proof
      -- endpoints without inserting extra clock steps into the track.
      Coords : (a b : Σ C H) → Type ℓ
      Coords (c , x , h) (d , y , k) = Σ[ q ∈ c ≡ d ] Σ[ t ∈ x ≡ y ]
        PathP (λ i → PC (q i) (t i)) h k

      parse : (a b : Σ C H) → (a ≡ b) ≃ Coords a b
      parse a b = isoToEquiv (iso (λ p → cong fst p , (λ i → fst (snd (p i))) , (λ i → snd (snd (p i))))
        (λ { (q , t , h) i → q i , t i , h i }) (λ _ → refl) (λ _ → refl))

      path-chart : (z : Src) → (α (fst z) ≡ β (snd z)) ≃
        (to-left (fst (fst read-both z)) ≡ to-right (snd (fst read-both z)))
      path-chart ((w , x , h) , e , y , k) = parse (α (w , x , h)) (β (e , y , k))
        ∙ₑ Σ-cong-equiv-snd (λ q → Σ-cong-equiv-snd (λ t → pathToEquiv
          (λ j → PathP (λ i → PC (q i) (t i)) (secEq (wc w x) h (~ j)) (secEq (ec e y) k (~ j)))))
        ∙ₑ invEquiv (parse (to-left (fst read-west (w , x , h))) (to-right (fst read-east (e , y , k))))

      charts : Pullback α β ≃ Pullback to-left to-right
      charts = Σ-cong-equiv-snd path-chart
        ∙ₑ Σ-cong-equiv-fst {B = λ (z : Dst) → to-left (fst z) ≡ to-right (snd z)} read-both

    result : Square (Σ U (Grant PU)) (Σ W (Grant PW)) (Σ E (Grant PE)) (Σ C (Grant PC))
    result = square to-left to-right (load ∙ₑ Core.shared H (Core.retain V PC) ∙ₑ charts)
      where
      load : Σ U (Grant PU) ≃ (Σ[ u ∈ U ] H (left s (west s u)))
      load = Σ-cong-equiv-snd λ u → Σ-cong-equiv-snd λ x → uw u x ∙ₑ wc (west s u) x

    -- These projection laws ensure a repeated telescope extension
    -- uses the original raw prefixes and preserves every new value.
    west-prefix : (u : Σ U (Grant PU)) → fst (west result u) ≡ west s (fst u)
    west-prefix _ = refl
    east-prefix : (u : Σ U (Grant PU)) → fst (east result u) ≡ east s (fst u)
    east-prefix _ = refl
    west-value : (u : Σ U (Grant PU)) → fst (snd (west result u)) ≡ fst (snd u)
    west-value _ = refl
    east-value : (u : Σ U (Grant PU)) → fst (snd (east result u)) ≡ fst (snd u)
    east-value _ = refl
    left-value : (w : Σ W (Grant PW)) → fst (snd (left result w)) ≡ fst (snd w)
    left-value _ = refl
    right-value : (e : Σ E (Grant PE)) → fst (snd (right result e)) ≡ fst (snd e)
    right-value _ = refl

    track-prefix : (u : Σ U (Grant PU)) (i : I) → fst (track result u i) ≡ track s (fst u) i
    track-prefix _ _ = refl
    track-value : (u : Σ U (Grant PU)) (i : I) → fst (snd (track result u i)) ≡ fst (snd u)
    track-value _ _ = refl

    module Arrivals (w : W) (x : V) (h : PW w x) (e : E) (y : V) (k : PE e y) where
      private module Whole = Reconcile to-left to-right (glue result) using (views; residual)

      Merges = fiber Whole.views ((w , x , h) , (e , y , k))
      Routes = (left s w ≡ right s e) × (x ≡ y)

      Warrant : Routes → Type ℓ
      Warrant (q , t) = PathP (λ i → PC (q i) (t i)) (fst (wc w x) h) (fst (ec e y) k)

      classify : Merges ≃ Σ Routes Warrant
      classify = Whole.residual (w , x , h) (e , y , k)
        ∙ₑ parse (to-left (w , x , h)) (to-right (e , y , k))
        ∙ₑ isoToEquiv (iso (λ { (q , t , p) → (q , t) , p })
          (λ { ((q , t) , p) → q , t , p }) (λ _ → refl) (λ _ → refl))

      route : Merges → Routes
      route z = fst (fst classify z)

      -- Once the old cut motion and the newest raw-value motion are
      -- both chosen, their displayed warrant line is the entire unpaid
      -- requirement. Higher comparisons between payments remain visible.
      unpaid : (r : Routes) → fiber route r ≃ Warrant r
      unpaid r = Σ-cong-equiv-fst {B = λ z → fst z ≡ r} classify
        ∙ₑ invEquiv (fiberProjEquiv Routes Warrant r)

      regraft : (r : Routes) → Warrant r → fiber route r
      regraft r = invEq (unpaid r)

  both = Shared.result
