{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseTyping where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Agda.Builtin.Nat using (_==_)
open import ReplyUniverse

up : (ℕ → ℕ) → ℕ → ℕ
up f zero = zero
up f (suc i) = suc (f i)

rename : (ℕ → ℕ) → Term → Term
rename f (var i) = var (f i)
rename f (lit n) = lit n
rename f (add a b) = add (rename f a) (rename f b)
rename f (bind a b) = bind (rename f a) (rename (up f) b)
rename f (known r k v) = known r k v
rename f (seal r k v) = seal (rename f r) (rename f k) (rename f v)

weaken : Ty → Ty
weaken RNat = RNat
weaken (RGround r k) = RGround (rename suc r) (rename suc k)

liftSub : (ℕ → Term) → ℕ → Term
liftSub σ zero = var 0
liftSub σ (suc i) = rename suc (σ i)

sub : (ℕ → Term) → Term → Term
sub σ (var i) = σ i
sub σ (lit n) = lit n
sub σ (add a b) = add (sub σ a) (sub σ b)
sub σ (bind a b) = bind (sub σ a) (sub (liftSub σ) b)
sub σ (known r k v) = known r k v
sub σ (seal r k v) = seal (sub σ r) (sub σ k) (sub σ v)

single : Term → ℕ → Term
single t zero = t
single t (suc i) = var i

instantiate : Term → Ty → Ty
instantiate t RNat = RNat
instantiate t (RGround r k) = RGround (sub (single t) r) (sub (single t) k)

val-ren : ∀ f t ρ → val (rename f t) ρ ≡ val t (λ i → ρ (f i))
val-ren f (var i) ρ = refl
val-ren f (lit n) ρ = refl
val-ren f (add a b) ρ = cong₂ _+_ (val-ren f a ρ) (val-ren f b ρ)
val-ren f (bind a b) ρ = val-ren (up f) b _ ∙ cong (val b) (funExt λ where
  zero → val-ren f a ρ
  (suc i) → refl)
val-ren f (known r k v) ρ = refl
val-ren f (seal r k t) ρ = val-ren f t ρ

val-sub : ∀ σ t ρ → val (sub σ t) ρ ≡ val t (λ i → val (σ i) ρ)
val-sub σ (var _) _ = refl
val-sub σ (lit _) _ = refl
val-sub σ (add a b) ρ = cong₂ _+_ (val-sub σ a ρ) (val-sub σ b ρ)
val-sub σ (bind a b) ρ = val-sub (liftSub σ) b _ ∙ cong (val b) (funExt λ where
  zero → val-sub σ a ρ
  (suc i) → val-ren suc (σ i) (extend (val (sub σ a) ρ) ρ))
val-sub σ (known r k v) ρ = refl
val-sub σ (seal r k t) ρ = val-sub σ t ρ

addr-weaken : ∀ A ρ → addr (weaken A) ρ ≡ addr A (λ i → ρ (suc i))
addr-weaken RNat ρ = refl
addr-weaken (RGround r k) ρ = cong₂ ground (val-ren suc r ρ) (val-ren suc k ρ)

addr-instantiate : ∀ t B ρ → addr (instantiate t B) ρ ≡ addr B (extend (val t ρ) ρ)
addr-instantiate t RNat ρ = refl
addr-instantiate t (RGround r k) ρ =
  cong₂ ground (val-sub (single t) r ρ) (val-sub (single t) k ρ)
  ∙ cong (addr (RGround r k)) (funExt λ where zero → refl ; (suc i) → refl)

Context = List Ty

data Lookup : Context → ℕ → Ty → Type where
  here : ∀ {Γ A} → Lookup (A ∷ Γ) 0 (weaken A)
  there : ∀ {Γ A B i} → Lookup Γ i A → Lookup (B ∷ Γ) (suc i) (weaken A)

-- Native typing before the checker’s additional definitional conversions.
data Has (Γ : Context) : Term → Ty → Type where
  fetch : ∀ {i A} → Lookup Γ i A → Has Γ (var i) A
  literal : ∀ {n} → Has Γ (lit n) RNat
  plus : ∀ {a b} → Has Γ a RNat → Has Γ b RNat → Has Γ (add a b) RNat
  fact-literal : ∀ {r k v} → Has Γ (known r k v) (RGround (lit r) (lit k))
  sealed : ∀ {r k v} → Has Γ r RNat → Has Γ k RNat → Has Γ v (RGround r k) → Has Γ (seal r k v) (RGround r k)
  bound : ∀ {a b A B} → Has Γ a A → Has (A ∷ Γ) b B → Has Γ (bind a b) (instantiate a B)

data WF (Γ : Context) : Ty → Type where
  number : WF Γ RNat
  indexed : ∀ {r k} → Has Γ r RNat → Has Γ k RNat → WF Γ (RGround r k)

data Formed (Γ : Context) : Program → Type where
  returnT : ∀ {A t} → WF Γ A → Has Γ t A → Formed Γ (yield A t)
  readT : ∀ {A k} → WF Γ A → Formed (A ∷ Γ) k → Formed Γ (read A k)
  splitT : ∀ {a b p q} → Has Γ a RNat → Has Γ b RNat →
    Formed Γ p → Formed Γ q → Formed Γ (branch a b p q)

-- A derivation retains the indexed declarations that were actually read.
data Extension (Γ : Context) : ℕ → Context → Type where
  stay : Extension Γ 0 Γ
  take : ∀ {A n Δ} → Extension (A ∷ Γ) n Δ → Extension Γ (suc n) Δ

module Cut {e : Level} (J : ℕ → ℕ → ℕ → Type e) where
  Evidence : Addr → ℕ → Type e
  Evidence nat v = Unit*
  Evidence (ground r k) v = J r k v

  Entry : Addr → Type e
  Entry a = Σ ℕ (Evidence a)

  Env : Context → Row → Type e
  Env [] _ = Unit*
  Env (A ∷ Γ) ρ = Env Γ (λ i → ρ (suc i)) × Evidence (addr A (λ i → ρ (suc i))) (ρ 0)

  -- The caller supplies evidence only where the selected path or a
  -- consumed ground field cites a fact. An arbitrary cut can revoke it.
  Supported : Term → Type e
  Supported (lit _) = Unit*
  Supported (var _) = Unit*
  Supported (known r k v) = J r k v
  Supported (add a b) = Supported a × Supported b
  Supported (bind a b) = Supported a × Supported b
  Supported (seal r k v) = Supported r × Supported k × Supported v

  SupportedTy : Ty → Type e
  SupportedTy RNat = Unit*
  SupportedTy (RGround r k) = Supported r × Supported k

  lookup : ∀ {Γ i A} → Lookup Γ i A → (ρ : Row) → Env Γ ρ → Evidence (addr A ρ) (ρ i)
  lookup (here {A = A}) ρ E = subst (λ a → Evidence a (ρ 0)) (sym (addr-weaken A ρ)) (snd E)
  lookup (there {A = A} {i = i} d) ρ E = subst (λ a → Evidence a (ρ (suc i)))
    (sym (addr-weaken A ρ)) (lookup d _ (fst E))

  sound : ∀ {Γ t A} → Has Γ t A → (ρ : Row) → Env Γ ρ → Supported t → Evidence (addr A ρ) (val t ρ)
  sound (fetch d) ρ E _ = lookup d ρ E
  sound literal _ _ _ = tt*
  sound (plus _ _) _ _ _ = tt*
  sound fact-literal _ _ h = h
  sound (sealed _ _ d) ρ E h = sound d ρ E (snd (snd h))
  sound (bound {a = a} {B = B} d s) ρ E h =
    subst (λ A → Evidence A _) (sym (addr-instantiate a B ρ))
      (sound s (extend (val a ρ) ρ) (E , sound d ρ E (fst h)) (snd h))

  Needs : Program → Words → Type e
  Needs (yield A t) vs = SupportedTy A × Supported t
  Needs (read A _) vs = SupportedTy A
  Needs (branch a b p q) vs with eval a vs == eval b vs
  ... | true = Supported a × Supported b × Needs p vs
  ... | false = Supported a × Supported b × Needs q vs

  Ready : Context → Words → Head → Type e
  Ready Γ vs (value A v) = WF Γ A × Evidence (address A vs) v
  Ready Γ vs (await A k) = Lift {j = e} (WF Γ A × Formed (A ∷ Γ) k)

  head-sound : ∀ {Γ p} → Formed Γ p → (vs : Words) → Env Γ (registers vs) →
    Needs p vs → Ready Γ vs (peek p vs)
  head-sound (returnT wf d) vs E h = wf , sound d _ E (snd h)
  head-sound (readT wf k) vs E h = lift (wf , k)
  head-sound (splitT {a = a} {b = b} _ _ p q) vs E h with eval a vs == eval b vs
  ... | true = head-sound p vs E (snd (snd h))
  ... | false = head-sound q vs E (snd (snd h))

  Accepted : Program → Words → Words → Type e
  Accepted p vs [] = Unit*
  Accepted p vs (v ∷ xs) with peek p vs
  ... | value _ _ = ⊥*
  ... | await A k = Needs p vs × Evidence (address A vs) v × Accepted k (v ∷ vs) xs

  record Landing (Γ : Context) (p : Program) (vs xs : Words) : Type e where
    field
      context : Context
      residual : Program
      binders : Extension Γ (length xs) context
      formed : Formed context residual
      environment : Env context (registers (push vs xs))
      readback : walk p vs xs ≡ just (residual , push vs xs)

  private
    record Saw (p : Program) (vs : Words) (h : Head) : Type where
      constructor saw
      field at : peek p vs ≡ h

  land : ∀ {Γ p} → Formed Γ p → (vs xs : Words) → Env Γ (registers vs) →
    Accepted p vs xs → Landing Γ p vs xs
  land {Γ} {p} d vs [] E _ = record
    { context = Γ ; residual = p ; binders = stay ; formed = d ; environment = E ; readback = refl }
  land {Γ} {p} d vs (v ∷ xs) E acc with peek p vs | saw {p} {vs} refl | head-sound d vs E
  ... | value _ _ | _ | _ = Cubical.Data.Empty.Base.rec* acc
  ... | await A k | view | infer = record
    { context = L.context ; residual = L.residual ; binders = take L.binders ; formed = L.formed
    ; environment = L.environment ; readback = cong (on-head nothing (λ _ k → walk k (v ∷ vs) xs)) (Saw.at view) ∙ L.readback }
    where
    next = snd (lower (infer (fst acc)))
    module L = Landing (land next (v ∷ vs) xs (E , fst (snd acc)) (snd (snd acc)))
