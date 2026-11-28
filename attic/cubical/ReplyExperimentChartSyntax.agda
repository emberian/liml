{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Vec.Base public using (Vec; []; _∷_)
import Cubical.Data.Vec.Base as V
import Cubical.Data.List.Base as List
import Cubical.Data.Fin.Recursive.Base as F
import ReplyUniverse as R
import ReplyUniverseTyping as RC

-- Slot zero is the head (also the newest binder). Each output coordinate
-- sees the same input row, so one source slot can be used multiple times.
Values : ℕ → Type
Values = Vec ℕ

data Term (n : ℕ) : Type where
  var : F.Fin n → Term n
  lit : ℕ → Term n
  add : Term n → Term n → Term n
  bind : Term n → Term (suc n) → Term n
  -- A ground witness can be checked while the numeric result ignores it.
  check : (root key candidate result : ℕ) → Term n

Chart : ℕ → ℕ → Type
Chart n m = Vec (Term n) m

private
  get : ∀ {n} {A : Type} → Vec A n → F.Fin n → A
  get [] ()
  get (x ∷ xs) F.zero = x
  get (x ∷ xs) (F.suc i) = get xs i

  tabulate : ∀ {A : Type} (n : ℕ) → (F.Fin n → A) → Vec A n
  tabulate zero f = []
  tabulate (suc n) f = f F.zero ∷ tabulate n (λ i → f (F.suc i))

  get-tab : ∀ {A : Type} (n : ℕ) (f : F.Fin n → A) (i : F.Fin n) → get (tabulate n f) i ≡ f i
  get-tab (suc n) f F.zero = refl
  get-tab (suc n) f (F.suc i) = get-tab n (λ j → f (F.suc j)) i

  get-map : ∀ {A B : Type} {n} (f : A → B) (xs : Vec A n) (i : F.Fin n) →
    get (V.map f xs) i ≡ f (get xs i)
  get-map f (x ∷ xs) F.zero = refl
  get-map f (x ∷ xs) (F.suc i) = get-map f xs i

  tab-get : ∀ {A : Type} {n} (xs : Vec A n) → tabulate n (get xs) ≡ xs
  tab-get [] = refl
  tab-get (x ∷ xs) = cong (x ∷_) (tab-get xs)

  vec-ext : ∀ {A : Type} {n} (xs ys : Vec A n) → ((i : F.Fin n) → get xs i ≡ get ys i) → xs ≡ ys
  vec-ext {n = n} xs ys h = sym (tab-get xs) ∙ cong (tabulate n) (funExt h) ∙ tab-get ys

eval : ∀ {n} → Term n → Values n → ℕ
eval (var i) xs = get xs i
eval (lit v) _ = v
eval (add a b) xs = eval a xs + eval b xs
eval (bind a b) xs = eval b (eval a xs ∷ xs)
eval (check _ _ _ v) _ = v

act : ∀ {n m} → Chart n m → Values n → Values m
act σ xs = V.map (λ t → eval t xs) σ

private
  under : ∀ {m n} → (F.Fin m → F.Fin n) → F.Fin (suc m) → F.Fin (suc n)
  under f F.zero = F.zero
  under f (F.suc i) = F.suc (f i)

  rename : ∀ {m n} → (F.Fin m → F.Fin n) → Term m → Term n
  rename f (var i) = var (f i)
  rename f (lit v) = lit v
  rename f (add a b) = add (rename f a) (rename f b)
  rename {m} {n} f (bind a b) = bind (rename f a) (rename (under {m} {n} f) b)
  rename f (check r k v out) = check r k v out

  ren-eval : ∀ {m n} (f : F.Fin m → F.Fin n) (t : Term m) (xs : Values n) (ys : Values m)
    → ((i : F.Fin m) → get xs (f i) ≡ get ys i) → eval (rename f t) xs ≡ eval t ys
  ren-eval f (var i) xs ys h = h i
  ren-eval f (lit v) xs ys h = refl
  ren-eval f (add a b) xs ys h = cong₂ _+_ (ren-eval f a xs ys h) (ren-eval f b xs ys h)
  ren-eval {m} {n} f (bind a b) xs ys h =
    ren-eval (under {m} {n} f) b (eval (rename f a) xs ∷ xs) (eval a ys ∷ ys)
      λ { F.zero → ren-eval f a xs ys h ; (F.suc i) → h i }
  ren-eval f (check r k v out) xs ys h = refl

  liftChart : ∀ {n m} → Chart n m → Chart (suc n) (suc m)
  liftChart σ = var F.zero ∷ V.map (rename F.suc) σ

  lift-act : ∀ {n m} (σ : Chart n m) (v : ℕ) (xs : Values n) →
    act (liftChart σ) (v ∷ xs) ≡ v ∷ act σ xs
  lift-act [] v xs = refl
  lift-act (a ∷ σ) v xs = cong (v ∷_) (cong₂ _∷_
    (ren-eval F.suc a (v ∷ xs) xs (λ _ → refl)) (cong V.tail (lift-act σ v xs)))

substTerm : ∀ {n m} → Chart n m → Term m → Term n
substTerm σ (var i) = get σ i
substTerm σ (lit v) = lit v
substTerm σ (add a b) = add (substTerm σ a) (substTerm σ b)
substTerm σ (bind a b) = bind (substTerm σ a) (substTerm (liftChart σ) b)
substTerm σ (check r k v out) = check r k v out

eval-subst : ∀ {n m} (σ : Chart n m) (t : Term m) (xs : Values n) →
  eval (substTerm σ t) xs ≡ eval t (act σ xs)
eval-subst σ (var i) xs = sym (get-map (λ t → eval t xs) σ i)
eval-subst σ (lit v) xs = refl
eval-subst σ (add a b) xs = cong₂ _+_ (eval-subst σ a xs) (eval-subst σ b xs)
eval-subst σ (bind a b) xs = eval-subst (liftChart σ) b (eval (substTerm σ a) xs ∷ xs) ∙
  cong (eval b) (lift-act σ (eval (substTerm σ a) xs) xs ∙ cong (_∷ act σ xs) (eval-subst σ a xs))
eval-subst σ (check r k v out) xs = refl

identity : (n : ℕ) → Chart n n
identity n = tabulate n var

compose : ∀ {n m k} → Chart n m → Chart m k → Chart n k
compose σ = V.map (substTerm σ)

act-id : ∀ {n} (xs : Values n) → act (identity n) xs ≡ xs
act-id {n} xs = vec-ext _ xs λ i → get-map (λ t → eval t xs) (identity n) i ∙
  cong (λ t → eval t xs) (get-tab n var i)

act-compose : ∀ {n m k} (σ : Chart n m) (τ : Chart m k) (xs : Values n) →
  act (compose σ τ) xs ≡ act τ (act σ xs)
act-compose σ [] xs = refl
act-compose σ (t ∷ τ) xs = cong₂ _∷_ (eval-subst σ t xs) (act-compose σ τ xs)

act-assoc : ∀ {a b c d} (σ : Chart a b) (τ : Chart b c) (υ : Chart c d) (xs : Values a) →
  act (compose (compose σ τ) υ) xs ≡ act (compose σ (compose τ υ)) xs
act-assoc σ τ υ xs =
  act-compose (compose σ τ) υ xs ∙ cong (act υ) (act-compose σ τ xs) ∙
  sym (act-compose τ υ (act σ xs)) ∙ sym (act-compose σ (compose τ υ) xs)

pair : ℕ → ℕ → Values 2
pair x y = x ∷ y ∷ []

coordinates : Values 2 → ℕ × ℕ
coordinates xs = V.head xs , V.head (V.tail xs)

left right : Chart 2 2
left = var F.zero ∷ add (var F.zero) (var (F.suc F.zero)) ∷ []
right = add (var F.zero) (var (F.suc F.zero)) ∷ var (F.suc F.zero) ∷ []

left-pair : (x y : ℕ) → act left (pair x y) ≡ pair x (x + y)
left-pair x y = refl

right-pair : (x y : ℕ) → act right (pair x y) ≡ pair (x + y) y
right-pair x y = refl

-- Interpret the entire chart fragment in the resident reply-term calculus.
-- Native typing, evaluation and required cut evidence use its own constructors.
erase : ∀ {n} → Term n → R.Term
erase {n} (var i) = R.var (F.toℕ {n} i)
erase (lit v) = R.lit v
erase (add a b) = R.add (erase a) (erase b)
erase (bind a b) = R.bind (erase a) (erase b)
erase (check r k v out) = R.bind (R.known r k v) (R.lit out)

numbers : ℕ → RC.Context
numbers zero = List.[]
numbers (suc n) = R.RNat List.∷ numbers n

private
  index-typed : (n : ℕ) (i : F.Fin n) → RC.Lookup (numbers n) (F.toℕ {n} i) R.RNat
  index-typed (suc n) F.zero = RC.here
  index-typed (suc n) (F.suc i) = RC.there (index-typed n i)

native-type : ∀ {n} (t : Term n) → RC.Has (numbers n) (erase t) R.RNat
native-type {n} (var i) = RC.fetch (index-typed n i)
native-type (lit v) = RC.literal
native-type (add a b) = RC.plus (native-type a) (native-type b)
native-type (bind a b) = RC.bound {B = R.RNat} (native-type a) (native-type b)
native-type (check r k v out) = RC.bound {B = R.RNat} RC.fact-literal RC.literal

words : ∀ {n} → Values n → R.Words
words [] = List.[]
words (x ∷ xs) = x List.∷ words xs

private
  slot-value : ∀ {n} (xs : Values n) (i : F.Fin n) → R.registers (words xs) (F.toℕ {n} i) ≡ get xs i
  slot-value (x ∷ xs) F.zero = refl
  slot-value (x ∷ xs) (F.suc i) = slot-value xs i

native-value : ∀ {n} (t : Term n) (xs : Values n) → R.eval (erase t) (words xs) ≡ eval t xs
native-value (var i) xs = slot-value xs i
native-value (lit v) xs = refl
native-value (add a b) xs = cong₂ _+_ (native-value a xs) (native-value b xs)
native-value (bind a b) xs =
  cong (λ v → R.eval (erase b) (v List.∷ words xs)) (native-value a xs) ∙ native-value b (eval a xs ∷ xs)
native-value (check r k v out) xs = refl

guarded-constant : (r k v : ℕ) → Chart 0 1
guarded-constant r k v = check r k v 0 ∷ []

discard : Chart 1 1
discard = lit 0 ∷ []

module AtCut {e : Level} (J : ℕ → ℕ → ℕ → Type e) where
  module C = RC.Cut J

  Need : ∀ {n} → Term n → Type e
  Need t = C.Supported (erase t)

  -- Tuple application checks all components at this cut, in tuple order.
  Debt : ∀ {n m} → Chart n m → Type e
  Debt [] = Unit*
  Debt (t ∷ ts) = Need t × Debt ts

  private
    vars-ok : ∀ {n} (m : ℕ) (indices : F.Fin m → F.Fin n) →
      Debt (tabulate m (λ i → var (indices i)))
    vars-ok zero indices = tt*
    vars-ok (suc m) indices = tt* , vars-ok m (λ i → indices (F.suc i))

  identity-ok : (n : ℕ) → Debt (identity n)
  identity-ok n = vars-ok n (λ i → i)

  Staged : ∀ {n m k} → Chart n m → Chart m k → Type e
  Staged σ τ = Debt σ × Debt τ

  private
    select : ∀ {n m} (σ : Chart n m) (i : F.Fin m) → Debt σ → Need (get σ i)
    select (t ∷ ts) F.zero d = fst d
    select (t ∷ ts) (F.suc i) d = select ts i (snd d)

    ren-ok : ∀ {m n} (f : F.Fin m → F.Fin n) (t : Term m) → Need t → Need (rename f t)
    ren-ok f (var i) d = tt*
    ren-ok f (lit v) d = d
    ren-ok f (add a b) (p , q) = ren-ok f a p , ren-ok f b q
    ren-ok {m} {n} f (bind a b) (p , q) = ren-ok f a p , ren-ok (under {m} {n} f) b q
    ren-ok f (check r k v out) d = d

    weakened : ∀ {n m} (σ : Chart n m) → Debt σ → Debt (V.map (rename {n = suc n} F.suc) σ)
    weakened [] d = tt*
    weakened (t ∷ ts) (p , q) = ren-ok F.suc t p , weakened ts q

  subst-ok : ∀ {n m} (σ : Chart n m) (t : Term m) → Debt σ → Need t → Need (substTerm σ t)
  subst-ok σ (var i) d _ = select σ i d
  subst-ok σ (lit v) _ h = h
  subst-ok σ (add a b) d (p , q) = subst-ok σ a d p , subst-ok σ b d q
  subst-ok σ (bind a b) d (p , q) = subst-ok σ a d p , subst-ok (liftChart σ) b (tt* , weakened σ d) q
  subst-ok σ (check r k v out) d h = h

  composite-ok : ∀ {n m k} (σ : Chart n m) (τ : Chart m k) → Staged σ τ → Debt (compose σ τ)
  composite-ok σ [] ds = tt*
  composite-ok σ (t ∷ ts) (dσ , dt , ds) = subst-ok σ t dσ dt , composite-ok σ ts (dσ , ds)

  -- Fusion keeps the numeric answer but can delete an eagerly checked fact.
  fused-no-debt : (r k v : ℕ) → Debt (compose (guarded-constant r k v) discard)
  fused-no-debt r k v = tt* , tt*

  required : (r k v : ℕ) → Staged (guarded-constant r k v) discard → J r k v
  required r k v (d , ds) = fst (fst d)

  accepts-with : (r k v : ℕ) → J r k v → Staged (guarded-constant r k v) discard
  accepts-with r k v j = ((j , tt*) , tt*) , (tt* , tt*)

module EmptyCut = AtCut (λ _ _ _ → ⊥)

empty-cut-rejects-stages : (r k v : ℕ) → EmptyCut.Staged (guarded-constant r k v) discard → ⊥
empty-cut-rejects-stages = EmptyCut.required
