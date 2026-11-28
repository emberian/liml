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

-- The equations hold as paths of the written programs, before evaluating
-- any expression or choosing a branch of the resident.
identity : ∀ {n} → Subst n n
identity = ref

after : ∀ {n m k} → Subst n m → Subst m k → Subst n k
after σ τ v = splice τ (σ v)

private
  interchange : ∀ {n m n′ m′} (σ : Subst n m) (τ : Subst n′ m′) (r : Ren n n′) (s : Ren m m′) →
    (∀ v → τ (r v) ≡ rename s (σ v)) → (e : Expr n) → splice τ (rename r e) ≡ rename s (splice σ e)
  interchange σ τ r s h (lit b) = refl
  interchange σ τ r s h (ref i) = h i
  interchange σ τ r s h (mux e t f) i =
    mux (interchange σ τ r s h e i) (interchange σ τ r s h t i) (interchange σ τ r s h f i)

splice-id : ∀ {n} (e : Expr n) → splice identity e ≡ e
splice-id (lit b) = refl
splice-id (ref i) = refl
splice-id (mux e t f) i = mux (splice-id e i) (splice-id t i) (splice-id f i)

splice-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) (e : Expr n) →
  splice τ (splice σ e) ≡ splice (after σ τ) e
splice-comp σ τ (lit b) = refl
splice-comp σ τ (ref i) = refl
splice-comp σ τ (mux e t f) i = mux (splice-comp σ τ e i) (splice-comp σ τ t i) (splice-comp σ τ f i)

lift-id : ∀ {n} → liftS (identity {n}) ≡ identity
lift-id = funExt λ { here → refl ; (there v) → refl }

lift-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) → after (liftS σ) (liftS τ) ≡ liftS (after σ τ)
lift-comp σ τ = funExt λ { here → refl ; (there v) → interchange τ (liftS τ) there there (λ _ → refl) (σ v) }

lift₂-id : ∀ {n} → lift₂ (identity {n}) ≡ identity
lift₂-id = cong liftS lift-id ∙ lift-id

lift₂-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) → after (lift₂ σ) (lift₂ τ) ≡ lift₂ (after σ τ)
lift₂-comp σ τ = lift-comp (liftS σ) (liftS τ) ∙ cong liftS (lift-comp σ τ)

wire-id : ∀ {n} (w : Wire n) → wire-sub identity w ≡ w
wire-id (wire x y z) i = wire (splice-id x i) (splice-id y i) (splice-id z i)

wire-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) (w : Wire n) →
  wire-sub τ (wire-sub σ w) ≡ wire-sub (after σ τ) w
wire-comp σ τ (wire x y z) i = wire (splice-comp σ τ x i) (splice-comp σ τ y i) (splice-comp σ τ z i)

method-id : ∀ {n} (t : Method n) → method-sub identity t ≡ t
method-id (askM w k) i = askM (wire-id w i) ((cong (λ σ → method-sub σ k) lift₂-id ∙ method-id k) i)
method-id (ifM b t f) i = ifM (splice-id b i) (method-id t i) (method-id f i)
method-id (deliver e t b) i = deliver (splice-id e i)
  ((cong (λ σ → splice σ t) lift₂-id ∙ splice-id t) i)
  ((cong (λ σ → splice σ b) lift₂-id ∙ splice-id b) i)

method-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) (t : Method n) →
  method-sub τ (method-sub σ t) ≡ method-sub (after σ τ) t
method-comp σ τ (askM w k) i = askM (wire-comp σ τ w i)
  ((method-comp (lift₂ σ) (lift₂ τ) k ∙ cong (λ ρ → method-sub ρ k) (lift₂-comp σ τ)) i)
method-comp σ τ (ifM e t f) i = ifM (splice-comp σ τ e i) (method-comp σ τ t i) (method-comp σ τ f i)
method-comp σ τ (deliver e t b) i = deliver (splice-comp σ τ e i)
  ((splice-comp (lift₂ σ) (lift₂ τ) t ∙ cong (λ ρ → splice ρ t) (lift₂-comp σ τ)) i)
  ((splice-comp (lift₂ σ) (lift₂ τ) b ∙ cong (λ ρ → splice ρ b) (lift₂-comp σ τ)) i)

producer-id : ∀ {n} (p : Producer n) → producer-sub identity p ≡ p
producer-id (offer s k a t) i = offer s (splice-id k i) (splice-id a i)
  ((cong (λ σ → method-sub σ t) lift₂-id ∙ method-id t) i)
producer-id (askP w k) i = askP (wire-id w i) ((cong (λ σ → producer-sub σ k) lift₂-id ∙ producer-id k) i)
producer-id (ifP b t f) i = ifP (splice-id b i) (producer-id t i) (producer-id f i)

producer-comp : ∀ {n m k} (σ : Subst n m) (τ : Subst m k) (p : Producer n) →
  producer-sub τ (producer-sub σ p) ≡ producer-sub (after σ τ) p
producer-comp σ τ (offer s k a t) i = offer s (splice-comp σ τ k i) (splice-comp σ τ a i)
  ((method-comp (lift₂ σ) (lift₂ τ) t ∙ cong (λ ρ → method-sub ρ t) (lift₂-comp σ τ)) i)
producer-comp σ τ (askP w k) i = askP (wire-comp σ τ w i)
  ((producer-comp (lift₂ σ) (lift₂ τ) k ∙ cong (λ ρ → producer-sub ρ k) (lift₂-comp σ τ)) i)
producer-comp σ τ (ifP b t f) i = ifP (splice-comp σ τ b i) (producer-comp σ τ t i) (producer-comp σ τ f i)
