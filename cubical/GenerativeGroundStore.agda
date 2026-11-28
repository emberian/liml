{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundStore where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (injSuc; inj-+m)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length; [_])
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true; ¬true→false)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
open import PureLambdaDiscrete using (varIndex; varIndex-inj; varDiscrete)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaDenotation
import GenerativeGroundOwnership as O

module D = PureLambdaDenotation.Model ℕ ℕ

-- Wire declarations are in order of introduction. The lookup stack has its
-- newest binding at zero. A permanent local ID is the size of the prefix
-- that introduced the name; two names may carry exactly the same address.
record Row : Type where
  constructor row
  field tag ref value : ℕ

data Slot : Type where
  name : (id address : ℕ) → Slot
  ticket : (owner address witness : ℕ) → Slot

width : ∀ {Γ} → O.Layout Γ → ℕ
width O.root = 0
width (O.key s) = suc (width s)
width (O.ticket s k) = suc (width s)

identity : ∀ {Γ} → O.Layout Γ → L.Var Γ L.key → ℕ
identity O.root ()
identity (O.key s) L.vz = width s
identity (O.key s) (L.vs v) = identity s v
identity (O.ticket s k) (L.vs v) = identity s v

prefix : ∀ {Γ A} → D.Env (Γ L.▻ A) → D.Env Γ
prefix ρ v = ρ (L.vs v)

store : ∀ {Γ} → O.Layout Γ → D.Env Γ → List Slot
store O.root ρ = []
store (O.key s) ρ = name (width s) (ρ L.vz) ∷ store s (prefix ρ)
store (O.ticket s k) ρ = ticket (identity s k) (ρ (L.vs k)) (ρ L.vz) ∷ store s (prefix ρ)

size : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) → length (store s ρ) ≡ width s
size O.root ρ = refl
size (O.key s) ρ = cong suc (size s (prefix ρ))
size (O.ticket s k) ρ = cong suc (size s (prefix ρ))

at : List Slot → ℕ → Maybe Slot
at [] n = nothing
at (x ∷ xs) zero = just x
at (x ∷ xs) (suc n) = at xs n

at-name : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (v : L.Var Γ L.key) →
  at (store s ρ) (varIndex v) ≡ just (name (identity s v) (ρ v))
at-name O.root ρ ()
at-name (O.key s) ρ L.vz = refl
at-name (O.key s) ρ (L.vs v) = at-name s (prefix ρ) v
at-name (O.ticket s k) ρ (L.vs v) = at-name s (prefix ρ) v

at-ticket : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (v : L.Var Γ L.ticket) →
  at (store s ρ) (varIndex v) ≡ just (ticket (identity s (O.owner s v)) (ρ (O.owner s v)) (ρ v))
at-ticket O.root ρ ()
at-ticket (O.key s) ρ (L.vs v) = at-ticket s (prefix ρ) v
at-ticket (O.ticket s k) ρ L.vz = refl
at-ticket (O.ticket s k) ρ (L.vs v) = at-ticket s (prefix ρ) v

declarations : ∀ {Γ} → O.Layout Γ → D.Env Γ → List Row
declarations O.root ρ = []
declarations (O.key s) ρ = declarations s (prefix ρ) ++ [ row 0 0 (ρ L.vz) ]
declarations (O.ticket s k) ρ = declarations s (prefix ρ) ++ [ row 1 (varIndex k) (ρ L.vz) ]

flatten : List Row → List ℕ
flatten [] = []
flatten (row tag ref value ∷ xs) = tag ∷ ref ∷ value ∷ flatten xs

-- The native gfw_put_rows prefixes this payload with its declaration count.
rows : ∀ {Γ} → O.Layout Γ → D.Env Γ → List ℕ
rows s ρ = flatten (declarations s ρ)

private
  snoc-length : (rs : List Row) (x : Row) → length (rs ++ [ x ]) ≡ suc (length rs)
  snoc-length [] x = refl
  snoc-length (r ∷ rs) x = cong suc (snoc-length rs x)

row-count : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) → length (declarations s ρ) ≡ width s
row-count O.root ρ = refl
row-count (O.key s) ρ = snoc-length (declarations s (prefix ρ)) _ ∙ cong suc (row-count s (prefix ρ))
row-count (O.ticket s k) ρ = snoc-length (declarations s (prefix ρ)) _ ∙ cong suc (row-count s (prefix ρ))

-- Parsing consumes exactly its count, leaving any enclosing wire suffix.
private
  prepend : Row → Maybe (List Row × List ℕ) → Maybe (List Row × List ℕ)
  prepend r nothing = nothing
  prepend r (just (rs , ws)) = just (r ∷ rs , ws)

read-rows : ℕ → List ℕ → Maybe (List Row × List ℕ)
read-rows zero ws = just ([] , ws)
read-rows (suc n) (t ∷ k ∷ v ∷ ws) = prepend (row t k v) (read-rows n ws)
read-rows (suc _) _ = nothing

private
  read-exact : (rs : List Row) (rest : List ℕ) →
    read-rows (length rs) (flatten rs ++ rest) ≡ just (rs , rest)
  read-exact [] rest = refl
  read-exact (row t k v ∷ rs) rest = cong (prepend (row t k v)) (read-exact rs rest)

read-store : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (rest : List ℕ) →
  read-rows (width s) (rows s ρ ++ rest) ≡ just (declarations s ρ , rest)
read-store s ρ rest = cong (λ n → read-rows n (rows s ρ ++ rest)) (sym (row-count s ρ))
  ∙ read-exact (declarations s ρ) rest

-- Mirrors gf_scope including the failures for a forged tag, reserved field,
-- forward reference or ticket-as-owner. The source theorem below quantifies
-- over all numeric worlds, with no precondition on physical addresses.
private
  chain : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  chain nothing f = nothing
  chain (just x) f = f x

  bind-ticket : List Slot → ℕ → Slot → Maybe (List Slot)
  bind-ticket env v (name id addr) = just (ticket id addr v ∷ env)
  bind-ticket env v (ticket _ _ _) = nothing

install : Row → List Slot → Maybe (List Slot)
install (row zero zero v) env = just (name (length env) v ∷ env)
install (row zero (suc _) _) env = nothing
install (row (suc zero) ref v) env = chain (at env ref) (bind-ticket env v)
install (row (suc (suc _)) _ _) env = nothing

scope : List Row → List Slot → Maybe (List Slot)
scope [] env = just env
scope (r ∷ rs) env = chain (install r env) (scope rs)

private
  assoc : ∀ {A B C : Type} (x : Maybe A) (f : A → Maybe B) (g : B → Maybe C) →
    chain x (λ u → chain (f u) g) ≡ chain (chain x f) g
  assoc nothing f g = refl
  assoc (just x) f g = refl

  scope-append : (rs tail : List Row) (env : List Slot) →
    scope (rs ++ tail) env ≡ chain (scope rs env) (scope tail)
  scope-append [] tail env = refl
  scope-append (r ∷ rs) tail env =
    cong (chain (install r env)) (funExt (scope-append rs tail))
    ∙ assoc (install r env) (scope rs) (scope tail)

scope-rows : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) →
  scope (declarations s ρ) [] ≡ just (store s ρ)
scope-rows O.root ρ = refl
scope-rows (O.key s) ρ =
  scope-append (declarations s (prefix ρ)) [ r ] []
  ∙ cong (λ x → chain x (scope [ r ])) (scope-rows s (prefix ρ))
  ∙ cong (λ n → just (name n (ρ L.vz) ∷ env)) (size s (prefix ρ))
  where
  r = row 0 0 (ρ L.vz)
  env = store s (prefix ρ)
scope-rows (O.ticket s k) ρ =
  scope-append (declarations s (prefix ρ)) [ r ] []
  ∙ cong (λ x → chain x (scope [ r ])) (scope-rows s (prefix ρ))
  ∙ cong (λ x → chain (chain x (bind-ticket env (ρ L.vz))) just) (at-name s (prefix ρ) k)
  where
  r = row 1 (varIndex k) (ρ L.vz)
  env = store s (prefix ρ)

private
  equal : ℕ → ℕ → Bool
  equal zero zero = true
  equal (suc x) (suc y) = equal x y
  equal _ _ = false

  same : (a : ℕ) → equal a a ≡ true
  same zero = refl
  same (suc a) = same a

  both : Bool → Bool → Bool
  both true b = b
  both false b = false

  keep : Bool → Row → Maybe Row
  keep true r = just r
  keep false r = nothing

  pair-slots : Maybe Slot → Maybe Slot → Maybe Row
  pair-slots (just (name i a)) (just (ticket j b v)) =
    keep (both (equal i j) (equal a b)) (row i a v)
  pair-slots _ _ = nothing

select : List Slot → ℕ → ℕ → Maybe Row
select env k t = pair-slots (at env k) (at env t)

select-owned : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (k : L.Var Γ L.key)
  (t : L.Var Γ L.ticket) → O.owner s t ≡ k →
  select (store s ρ) (varIndex k) (varIndex t) ≡ just (row (identity s k) (ρ k) (ρ t))
select-owned s ρ k t p =
  cong₂ pair-slots (at-name s ρ k) (at-ticket s ρ t)
  ∙ cong (λ z → pair-slots (just (name i a)) (just (ticket (identity s z) (ρ z) (ρ t)))) p
  ∙ cong (λ b → keep b (row i a (ρ t))) (cong₂ both (same i) (same a))
  where
  i = identity s k
  a = ρ k

-- Numeric IDs are positions from the oldest end. Their injectivity is
-- independent of all compared addresses, including the all-constant world.
id-position : ∀ {Γ} (s : O.Layout Γ) (k : L.Var Γ L.key) →
  suc (varIndex k + identity s k) ≡ width s
id-position O.root ()
id-position (O.key s) L.vz = refl
id-position (O.key s) (L.vs k) = cong suc (id-position s k)
id-position (O.ticket s w) (L.vs k) = cong suc (id-position s k)

identity-injective : ∀ {Γ} (s : O.Layout Γ) (k w : L.Var Γ L.key) →
  identity s k ≡ identity s w → k ≡ w
identity-injective s k w p = varIndex-inj (inj-+m {l = varIndex k} {m = identity s w} {n = varIndex w}
  (cong (varIndex k +_) (sym p) ∙ injSuc (id-position s k ∙ sym (id-position s w))))

private
  from-equal : (x y : ℕ) → equal x y ≡ true → x ≡ y
  from-equal zero zero _ = refl
  from-equal zero (suc _) p = Empty.rec (false≢true p)
  from-equal (suc _) zero p = Empty.rec (false≢true p)
  from-equal (suc x) (suc y) p = cong suc (from-equal x y p)

-- Every unrelated ticket is rejected, including one that happens to carry
-- exactly the same witness and address as an authorized ticket.
select-unowned : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (k : L.Var Γ L.key)
  (t : L.Var Γ L.ticket) → (O.owner s t ≡ k → ⊥) →
  select (store s ρ) (varIndex k) (varIndex t) ≡ nothing
select-unowned s ρ k t different =
  cong₂ pair-slots (at-name s ρ k) (at-ticket s ρ t)
  ∙ cong (λ b → keep (both b (equal (ρ k) (ρ o))) (row i (ρ k) (ρ t)))
    (¬true→false (equal i j) (λ eq → different (sym (identity-injective s k o (from-equal i j eq)))))
  where
  o = O.owner s t
  i = identity s k
  j = identity s o

-- Successful selection in the decoded store recovers source-level ancestry.
selected-owner : ∀ {Γ} (s : O.Layout Γ) (ρ : D.Env Γ) (k : L.Var Γ L.key)
  (t : L.Var Γ L.ticket) {r : Row} → select (store s ρ) (varIndex k) (varIndex t) ≡ just r →
  O.owner s t ≡ k
selected-owner s ρ k t success with varDiscrete (O.owner s t) k
... | yes p = p
... | no f = Empty.rec (¬nothing≡just (sym (select-unowned s ρ k t f) ∙ success))
