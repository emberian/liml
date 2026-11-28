{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredFiniteInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import AuthoredResidentSyntax as F

emptyEnv : F.Env zero
emptyEnv ()

private
  emptyEnv-η : (γ : F.Env zero) → emptyEnv ≡ γ
  emptyEnv-η γ = funExt λ ()

  push-η : ∀ {n} (γ : F.Env (suc n)) → F.push (γ F.here) (λ i → γ (F.there i)) ≡ γ
  push-η γ = funExt λ { F.here → refl ; (F.there _) → refl }

-- A branch fixes the newest lexical variable. After all variables have
-- been fixed, a leaf carries the evidence for the two initial cuts.
Table : ∀ {ℓ} (n : ℕ) → (F.Env n → Bool → Type ℓ) → Type ℓ
Table zero P = P emptyEnv false × P emptyEnv true
Table (suc n) P = Table n (λ γ → P (F.push false γ)) × Table n (λ γ → P (F.push true γ))

tabulate : ∀ {n ℓ} {P : F.Env n → Bool → Type ℓ} →
  ((γ : F.Env n) (w : Bool) → P γ w) → Table n P
tabulate {zero} f = f emptyEnv false , f emptyEnv true
tabulate {suc n} f = tabulate {n} (λ γ → f (F.push false γ)) ,
                     tabulate {n} (λ γ → f (F.push true γ))

private
  at-bit : ∀ {ℓ} {P : Bool → Type ℓ} → P false × P true → (b : Bool) → P b
  at-bit (l , r) false = l
  at-bit (l , r) true  = r

choose-bit : ∀ {ℓ k} {P : Bool → Type ℓ} {X : Bool → Type k} →
  ((b : Bool) → P b ⊎ X b) → ((b : Bool) → P b) ⊎ Σ Bool X
choose-bit {P = P} f with f false
... | inr x = inr (false , x)
... | inl l with f true
...   | inr x = inr (true , x)
...   | inl r = inl (at-bit {P = P} (l , r))

lookup : ∀ {n ℓ} {P : F.Env n → Bool → Type ℓ} →
  Table n P → (γ : F.Env n) (w : Bool) → P γ w
lookup {zero} {P = P} t γ w = subst (λ ρ → P ρ w) (emptyEnv-η γ) (at-bit {P = P emptyEnv} t w)
lookup {suc n} {P = P} t γ w =
  subst (λ ρ → P ρ w) (push-η γ)
    (lookup {n} {P = λ ρ → P (F.push (γ F.here) ρ)}
      (at-bit {P = λ b → Table n (λ ρ → P (F.push b ρ))} t (γ F.here))
      (λ i → γ (F.there i)) w)

-- Reading a certificate at any authored environment returns its section
-- there, including when its evidence depends on the entire environment.
lookup-tabulate : ∀ {n ℓ} {P : F.Env n → Bool → Type ℓ}
  (f : (γ : F.Env n) (w : Bool) → P γ w) (γ : F.Env n) (w : Bool) →
  lookup {n} {P = P} (tabulate {n} {P = P} f) γ w ≡ f γ w
lookup-tabulate {zero} f γ false = fromPathP (λ i → f (emptyEnv-η γ i) false)
lookup-tabulate {zero} f γ true = fromPathP (λ i → f (emptyEnv-η γ i) true)
lookup-tabulate {suc n} {P = P} f γ w =
  cong (subst (λ ρ → P ρ w) (push-η γ)) (branch (γ F.here)) ∙
  fromPathP (λ i → f (push-η γ i) w)
  where
  t = tabulate {suc n} {P = P} f
  ρ = λ i → γ (F.there i)
  branch : (b : Bool) →
    lookup {n} {P = λ δ → P (F.push b δ)}
      (at-bit {P = λ c → Table n (λ δ → P (F.push c δ))} t b) ρ w ≡ f (F.push b ρ) w
  branch false = lookup-tabulate {n} (λ δ → f (F.push false δ)) ρ w
  branch true = lookup-tabulate {n} (λ δ → f (F.push true δ)) ρ w

Located : ∀ {n ℓ} → (F.Env n → Bool → Type ℓ) → Type ℓ
Located {n} X = Σ[ γ ∈ F.Env n ] Σ[ w ∈ Bool ] X γ w

Counter : ∀ {n ℓ} → (F.Env n → Bool → Type ℓ) → Type ℓ
Counter P = Located (λ γ w → P γ w → ⊥)

-- Keep the supplied diagnostic, including its data, at the exact input
-- where it was emitted. The traversal tries false before true at each bit.
select-table : ∀ {n ℓ k} {P : F.Env n → Bool → Type ℓ} {X : F.Env n → Bool → Type k} →
  ((γ : F.Env n) (w : Bool) → P γ w ⊎ X γ w) → Table n P ⊎ Located X
select-table {zero} f with f emptyEnv false
... | inr x = inr (emptyEnv , false , x)
... | inl l with f emptyEnv true
...   | inr x = inr (emptyEnv , true , x)
...   | inl r = inl (l , r)
select-table {suc n} {P = P} {X = X} f with
  select-table {n} {P = λ γ → P (F.push false γ)} {X = λ γ → X (F.push false γ)}
    (λ γ → f (F.push false γ))
... | inr (γ , w , x) = inr (F.push false γ , w , x)
... | inl l with
  select-table {n} {P = λ γ → P (F.push true γ)} {X = λ γ → X (F.push true γ)}
    (λ γ → f (F.push true γ))
...   | inr (γ , w , x) = inr (F.push true γ , w , x)
...   | inl r = inl (l , r)

select : ∀ {n ℓ k} {P : F.Env n → Bool → Type ℓ} {X : F.Env n → Bool → Type k} →
  ((γ : F.Env n) (w : Bool) → P γ w ⊎ X γ w) →
  ((γ : F.Env n) (w : Bool) → P γ w) ⊎ Located X
select {n} {P = P} {X = X} f with select-table {n} {P = P} {X = X} f
... | inl t = inl (lookup {n} {P = P} t)
... | inr at = inr at

-- A published method may be invoked at any cut with any argument. Keep
-- each coordinate independent of the environment and the captured key.
select-invocations : ∀ {n ℓ k}
  {P : F.Env n → Bool → Bool → Bool → Type ℓ}
  {X : F.Env n → Bool → Bool → Bool → Type k} →
  ((γ : F.Env n) (key cut arg : Bool) → P γ key cut arg ⊎ X γ key cut arg) →
  ((γ : F.Env n) (key cut arg : Bool) → P γ key cut arg) ⊎
    (Σ[ γ ∈ F.Env n ] Σ[ key ∈ Bool ] Σ[ cut ∈ Bool ] Σ[ arg ∈ Bool ] X γ key cut arg)
select-invocations {n} {P = P} {X = X} f =
  select {n} {P = λ γ key → ∀ cut arg → P γ key cut arg}
             {X = λ γ key → Σ[ cut ∈ Bool ] Σ Bool (X γ key cut)}
    λ γ key → choose-bit {P = λ cut → ∀ arg → P γ key cut arg}
                          {X = λ cut → Σ Bool (X γ key cut)}
    λ cut → choose-bit {P = P γ key cut} {X = X γ key cut} (f γ key cut)

all-or-counter : ∀ {n ℓ} {P : F.Env n → Bool → Type ℓ} →
  ((γ : F.Env n) (w : Bool) → Dec (P γ w)) →
  ((γ : F.Env n) (w : Bool) → P γ w) ⊎ Counter P
all-or-counter {n} {P = P} d = select {n} {P = P} {X = λ γ w → P γ w → ⊥} split
  where
  split : ∀ γ w → P γ w ⊎ (P γ w → ⊥)
  split γ w with d γ w
  ... | yes p = inl p
  ... | no bad = inr bad
