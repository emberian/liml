{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)

data Slot : ℕ → Type where
  here : ∀ {n} → Slot (suc n)
  there : ∀ {n} → Slot n → Slot (suc n)

Env : ℕ → Type
Env n = Slot n → Bool

push : ∀ {n} → Bool → Env n → Env (suc n)
push b ρ here = b
push b ρ (there v) = ρ v

data Expr (n : ℕ) : Type where
  lit : Bool → Expr n
  ref : Slot n → Expr n
  mux : Expr n → Expr n → Expr n → Expr n

choose : ∀ {ℓ} {A : Type ℓ} → Bool → A → A → A
choose true x _ = x
choose false _ y = y

read : ∀ {n} → Expr n → Env n → Bool
read (lit b) ρ = b
read (ref i) ρ = ρ i
read (mux s t f) ρ = choose (read s ρ) (read t ρ) (read f ρ)

record Wire (n : ℕ) : Type where
  constructor wire
  field to kind tag : Expr n

data Mode : Type where
  scalar packet : Mode

-- After each primitive question the newest binders are the badge and
-- ticket, in that order. deliver's tag precedes its last query. Both
-- return fields can inspect that actual answer.
data Method (n : ℕ) : Type where
  askM : Wire n → Method (suc (suc n)) → Method n
  ifM : Expr n → Method n → Method n → Method n
  deliver : Expr n → Expr (suc (suc n)) → Expr (suc (suc n)) → Method n

-- offer closes its written method over the current lexical variables.
-- Its extra binders are the actual argument (here) and the call world.
data Producer (n : ℕ) : Type where
  offer : Mode → Expr n → Expr n → Method (suc (suc n)) → Producer n
  askP : Wire n → Producer (suc (suc n)) → Producer n
  ifP : Expr n → Producer n → Producer n → Producer n

Ren Subst : ℕ → ℕ → Type
Ren n m = Slot n → Slot m
Subst n m = Slot n → Expr m

rename : ∀ {n m} → Ren n m → Expr n → Expr m
rename σ (lit b) = lit b
rename σ (ref i) = ref (σ i)
rename σ (mux e t f) = mux (rename σ e) (rename σ t) (rename σ f)

splice : ∀ {n m} → Subst n m → Expr n → Expr m
splice σ (lit b) = lit b
splice σ (ref i) = σ i
splice σ (mux e t f) = mux (splice σ e) (splice σ t) (splice σ f)

liftS : ∀ {n m} → Subst n m → Subst (suc n) (suc m)
liftS σ here = ref here
liftS σ (there v) = rename there (σ v)

lift₂ : ∀ {n m} → Subst n m → Subst (suc (suc n)) (suc (suc m))
lift₂ σ = liftS (liftS σ)

wire-sub : ∀ {n m} → Subst n m → Wire n → Wire m
wire-sub σ (wire x y z) = wire (splice σ x) (splice σ y) (splice σ z)

method-sub : ∀ {n m} → Subst n m → Method n → Method m
method-sub σ (askM w k) = askM (wire-sub σ w) (method-sub (lift₂ σ) k)
method-sub σ (ifM e t f) = ifM (splice σ e) (method-sub σ t) (method-sub σ f)
method-sub σ (deliver tag t b) = deliver (splice σ tag) (splice (lift₂ σ) t) (splice (lift₂ σ) b)

producer-sub : ∀ {n m} → Subst n m → Producer n → Producer m
producer-sub σ (offer s d x m) = offer s (splice σ d) (splice σ x) (method-sub (lift₂ σ) m)
producer-sub σ (ifP e t f) = ifP (splice σ e) (producer-sub σ t) (producer-sub σ f)
producer-sub σ (askP w k) = askP (wire-sub σ w) (producer-sub (lift₂ σ) k)

pull : ∀ {n m} → Subst n m → Env m → Env n
pull σ ρ v = read (σ v) ρ

read-rename : ∀ {n m} (σ : Ren n m) (e : Expr n) (ρ : Env m) →
  read (rename σ e) ρ ≡ read e (λ v → ρ (σ v))
read-rename σ (lit b) ρ = refl
read-rename σ (ref v) ρ = refl
read-rename σ (mux e t f) ρ i = choose (read-rename σ e ρ i) (read-rename σ t ρ i) (read-rename σ f ρ i)

read-splice : ∀ {n m} (σ : Subst n m) (e : Expr n) (ρ : Env m) →
  read (splice σ e) ρ ≡ read e (pull σ ρ)
read-splice σ (lit b) ρ = refl
read-splice σ (ref i) ρ = refl
read-splice σ (mux e t f) ρ i = choose (read-splice σ e ρ i) (read-splice σ t ρ i) (read-splice σ f ρ i)

read-lift : ∀ {n m} (σ : Subst n m) (b : Bool) (ρ : Env m) →
  pull (liftS σ) (push b ρ) ≡ push b (pull σ ρ)
read-lift σ b ρ = funExt λ { here → refl ; (there v) → read-rename there (σ v) (push b ρ) }

read-lift₂ : ∀ {n m} (σ : Subst n m) (a b : Bool) (ρ : Env m) →
  pull (lift₂ σ) (push a (push b ρ)) ≡ push a (push b (pull σ ρ))
read-lift₂ σ a b ρ = read-lift (liftS σ) a (push b ρ) ∙ cong (push a) (read-lift σ b ρ)
