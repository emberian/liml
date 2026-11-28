{-# OPTIONS --cubical --safe --guardedness #-}
module FiniteDonors where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to firstSlot; suc to nextSlot)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.List.Properties using (map-∘)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentLanguage

-- Later keys, warrants, cuts and return terms can refer to every earlier
-- answer, whether its source was a local binding or a donor. A source flag
-- can change which remaining positions need a donor after observing a reply.
module Collect {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  open M

  data Layout {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ) : ℕ → Type (ℓ-suc ℓ) where
    done : ∀ {t} → Tm G (λ g → A (x g)) t → Layout Γ x A zero
    cached : ∀ {n q v} (key : Tm G (λ _ → X) q) →
      Tm G (λ g → F (q g)) v →
      Layout (extend Γ (evidence key)) (λ z → x (fst z)) A n → Layout Γ x A (suc n)
    missing : ∀ {n q u y} (key : Tm G (λ _ → X) q) →
      Tm G (λ g → F (gate (x g) (q g))) u →
      Tm (Σ G (λ g → F (q g))) (λ _ → X) y →
      Layout (extend Γ (evidence key)) y A n → Layout Γ x A (suc n)
    decide : ∀ {n b} → Tm G (λ _ → Flag) b → (Bool → Layout Γ x A n) → Layout Γ x A n

  -- Fusing each cached binding into the current substitution avoids issuing a
  -- protocol command for it. Only a missing row emits M.demand.
  compile : ∀ {G D Γ x A n} {Δ : Con D} {s : D → G} →
    Layout Γ x A n → Sub D G s → Body Δ (λ d → x (s d)) A
  compile (done t) σ = finish (inst t σ)
  compile (cached key value tail) σ = compile tail (cons σ (inst value σ))
  compile (missing key permit route tail) σ =
    demand (inst key σ) (inst permit σ) (inst route (liftSub σ)) (compile tail (liftSub σ))
  compile (decide flag arms) σ = choose (inst flag σ) (λ b → compile (arms b) σ)

  image : ∀ {G Γ x A n} → Tm G (λ _ → X) x → Ty One (λ z → A (snd z)) →
    Layout Γ x A n → Image Γ A
  image cutT resultT rows = archive _ cutT resultT (compile rows ident)

  Answers : ∀ {G Γ x A n} → Layout {G} Γ x A n → G → Type ℓ
  Answers (done _) g = Unit*
  Answers (cached _ value tail) g = Answers tail (g , meaning value g)
  Answers (missing key _ _ tail) g = Σ[ v ∈ F (meaning key g) ] Answers tail (g , v)
  Answers (decide flag arms) g = Answers (arms (lower (meaning flag g))) g

  outcome : ∀ {G Γ x A n} (rows : Layout {G} Γ x A n) (g : G) → Answers rows g → Σ X A
  outcome {x = x} (done t) g _ = x g , meaning t g
  outcome (cached _ value tail) g a = outcome tail (g , meaning value g) a
  outcome (missing _ _ _ tail) g (v , a) = outcome tail (g , v) a
  outcome (decide flag arms) g a = outcome (arms (lower (meaning flag g))) g a

  Ticket = Σ X F

  private
    Row : ℕ → Type ℓ
    Row zero = Unit*
    Row (suc n) = Σ Ticket (λ _ → Fin n → Ticket)

    -- Leave the arity general so matching on Fin computes under transport.
    readRow : ∀ {n} → Fin n → Row n → Ticket
    readRow firstSlot row = fst row
    readRow (nextSlot i) row = snd row i

  -- Each slot has a value even if the corresponding position was cached.
  lookup : ∀ {G Γ x A n} (rows : Layout {G} Γ x A n) (g : G) → Answers rows g → Fin n → Ticket
  lookup (done _) g a ()
  lookup (cached key value tail) g a i =
    readRow i ((meaning key g , meaning value g) , lookup tail (g , meaning value g) a)
  lookup (missing key _ _ tail) g (v , a) i =
    readRow i ((meaning key g , v) , lookup tail (g , v) a)
  lookup (decide flag arms) g a i = lookup (arms (lower (meaning flag g))) g a i

  requested : ∀ {G Γ x A n} (rows : Layout {G} Γ x A n) (g : G) → Answers rows g → List (Fin n)
  requested (done _) g a = []
  requested (cached _ value tail) g a = map nextSlot (requested tail (g , meaning value g) a)
  requested (missing key _ _ tail) g (v , a) = firstSlot ∷ map nextSlot (requested tail (g , v) a)
  requested (decide flag arms) g a = requested (arms (lower (meaning flag g))) g a

  log : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → List Ticket
  log (finish _) g _ = []
  log (choose flag arms) g ρ = log (arms (lower (meaning flag g))) g ρ
  log (demand key _ _ k) g (v , ρ) = (meaning key g , v) ∷ log k (g , v) ρ

  -- The open substitution is needed when a cached binding has been erased.
  -- All laws apply to the identity installation as well as to a regraft.
  runWith : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} →
    Layout Γ x A n → Sub D G s → Body Δ (λ d → x (s d)) A
  runWith Δ rows σ = compile rows σ

  feed : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) → Answers rows (s d) → Run (runWith Δ rows σ) d
  feed Δ (done t) σ d a = a
  feed Δ (cached _ value tail) σ d a = feed Δ tail (cons σ (inst value σ)) d a
  feed Δ (missing key _ _ tail) σ d (v , a) =
    v , feed (extend Δ (evidence (inst key σ))) tail (liftSub σ) (d , v) a
  feed Δ (decide flag arms) σ d a = feed Δ (arms (lower (meaning (inst flag σ) d))) σ d a

  extract : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) → Run (runWith Δ rows σ) d → Answers rows (s d)
  extract Δ (done t) σ d ρ = ρ
  extract Δ (cached _ value tail) σ d ρ = extract Δ tail (cons σ (inst value σ)) d ρ
  extract Δ (missing key _ _ tail) σ d (v , ρ) =
    v , extract (extend Δ (evidence (inst key σ))) tail (liftSub σ) (d , v) ρ
  extract Δ (decide flag arms) σ d ρ = extract Δ (arms (lower (meaning (inst flag σ) d))) σ d ρ

  extract-feed : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) (a : Answers rows (s d)) → extract Δ rows σ d (feed Δ rows σ d a) ≡ a
  extract-feed Δ (done t) σ d a = refl
  extract-feed Δ (cached _ value tail) σ d a = extract-feed Δ tail (cons σ (inst value σ)) d a
  extract-feed Δ (missing key _ _ tail) σ d (v , a) i =
    v , extract-feed (extend Δ (evidence (inst key σ))) tail (liftSub σ) (d , v) a i
  extract-feed Δ (decide flag arms) σ d a = extract-feed Δ (arms (lower (meaning (inst flag σ) d))) σ d a

  feed-extract : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) (ρ : Run (runWith Δ rows σ) d) → feed Δ rows σ d (extract Δ rows σ d ρ) ≡ ρ
  feed-extract Δ (done t) σ d ρ = refl
  feed-extract Δ (cached _ value tail) σ d ρ = feed-extract Δ tail (cons σ (inst value σ)) d ρ
  feed-extract Δ (missing key _ _ tail) σ d (v , ρ) i =
    v , feed-extract (extend Δ (evidence (inst key σ))) tail (liftSub σ) (d , v) ρ i
  feed-extract Δ (decide flag arms) σ d ρ = feed-extract Δ (arms (lower (meaning (inst flag σ) d))) σ d ρ

  classify : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) → P.Play (denote (runWith Δ rows σ) d) ≃ Answers rows (s d)
  classify Δ rows σ d = invEquiv (run-adequacy (runWith Δ rows σ) d) ∙ₑ
    isoToEquiv (iso (extract Δ rows σ d) (feed Δ rows σ d) (extract-feed Δ rows σ d) (feed-extract Δ rows σ d))

  result-law : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) (ρ : Run (runWith Δ rows σ) d) →
    (stop (runWith Δ rows σ) d ρ , result (runWith Δ rows σ) d ρ) ≡ outcome rows (s d) (extract Δ rows σ d ρ)
  result-law Δ (done t) σ d ρ = refl
  result-law Δ (cached _ value tail) σ d ρ = result-law Δ tail (cons σ (inst value σ)) d ρ
  result-law Δ (missing key _ _ tail) σ d (v , ρ) =
    result-law (extend Δ (evidence (inst key σ))) tail (liftSub σ) (d , v) ρ
  result-law Δ (decide flag arms) σ d ρ = result-law Δ (arms (lower (meaning (inst flag σ) d))) σ d ρ

  -- The actual key/reply transcript is exactly the ordered projection of the
  -- completed finite table onto the positions marked missing on this run.
  trace-law : ∀ {G D Γ x A n} (Δ : Con D) {s : D → G} (rows : Layout Γ x A n)
    (σ : Sub D G s) (d : D) (ρ : Run (runWith Δ rows σ) d) →
    let a = extract Δ rows σ d ρ in
    log (runWith Δ rows σ) d ρ ≡ map (lookup rows (s d) a) (requested rows (s d) a)
  trace-law Δ (done t) σ d ρ = refl
  trace-law Δ {s} rows@(cached key value tail) σ d ρ =
    trace-law Δ tail (cons σ (inst value σ)) d ρ ∙
    sym (map-∘ (lookup rows (s d) a) nextSlot (requested tail (s d , meaning value (s d)) a))
    where a = extract Δ rows σ d ρ
  trace-law Δ {s} rows@(missing key permit route tail) σ d (v , ρ) =
    cong ((meaning key (s d) , v) ∷_)
      (trace-law Δ' tail (liftSub σ) (d , v) ρ ∙
       sym (map-∘ (lookup rows (s d) (v , a)) nextSlot (requested tail (s d , v) a)))
    where
    Δ' = extend Δ (evidence (inst key σ))
    a = extract Δ' tail (liftSub σ) (d , v) ρ
  trace-law Δ (decide flag arms) σ d ρ = trace-law Δ (arms (lower (meaning (inst flag σ) d))) σ d ρ
