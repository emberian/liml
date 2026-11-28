{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardTable where

open import Cubical.Foundations.Prelude hiding (comp; Sub; empty; fill)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; _≟_; if_then_else_)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Vec.Base as V using (Vec; []; _∷_)
import Cubical.Data.Vec.Properties as VP
open VP.VecPath using (discreteA→discreteVecA)
import Cubical.Data.Fin.Recursive.Base as F
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary.Base using (Discrete; Dec; yes; no; ¬_)
import ReflectedRelationBase
import ReflectedGuardedModel

Bits = Vec Bool

-- Recursive Fin lets lookup compute along a transported vector without an
-- indexed match on successor injectivity.
index : ∀ {ℓ n} {A : Type ℓ} → F.Fin n → Vec A n → A
index i [] = Empty.rec i
index i (x ∷ xs) with i
... | F.zero = x
... | F.suc j = index j xs

-- The first subtree corresponds to true. The table's finite shape and
-- row order depend solely on the number of slots.
Table : ∀ {ℓ} → Type ℓ → ℕ → Type ℓ
Table A zero = A
Table A (suc n) = Table A n × Table A n

entry : ∀ {ℓ n} {A : Type ℓ} → Table A n → Bits n → A
entry t [] = t
entry t (true ∷ xs) = entry (fst t) xs
entry t (false ∷ xs) = entry (snd t) xs

tabulate : ∀ {ℓ} {A : Type ℓ} (n : ℕ) → (Bits n → A) → Table A n
tabulate zero f = f []
tabulate (suc n) f = tabulate n (λ xs → f (true ∷ xs)) , tabulate n (λ xs → f (false ∷ xs))

tabulate-β : ∀ {ℓ n} {A : Type ℓ} (f : Bits n → A) (xs : Bits n) →
  entry (tabulate n f) xs ≡ f xs
tabulate-β f [] = refl
tabulate-β f (true ∷ xs) = tabulate-β (λ ys → f (true ∷ ys)) xs
tabulate-β f (false ∷ xs) = tabulate-β (λ ys → f (false ∷ ys)) xs

table-ext : ∀ {ℓ n} {A : Type ℓ} (s t : Table A n) → ((xs : Bits n) → entry s xs ≡ entry t xs) → s ≡ t
table-ext {n = zero} s t h = h []
table-ext {n = suc n} s t h i =
  table-ext (fst s) (fst t) (λ xs → h (true ∷ xs)) i ,
  table-ext (snd s) (snd t) (λ xs → h (false ∷ xs)) i

table-discrete : (n : ℕ) → Discrete (Table Bool n)
table-discrete zero = _≟_
table-discrete (suc n) (l , r) (u , v) with table-discrete n l u | table-discrete n r v
... | yes p | yes q = yes (λ i → p i , q i)
... | no p | _ = no (λ e → p (cong fst e))
... | _ | no q = no (λ e → q (cong snd e))

-- Negative table equality computes a particular disagreeing row. This
-- separates a counterexample in the finite cube from an environment that
-- realizes it, which requires additional input.
apart-row : ∀ {n} (s t : Table Bool n) → ¬ (s ≡ t) →
  Σ[ xs ∈ Bits n ] ¬ (entry s xs ≡ entry t xs)
apart-row {zero} s t apart = [] , apart
apart-row {suc n} (l , r) (u , v) apart with table-discrete n l u
... | no left = let xs , ne = apart-row l u left in (true ∷ xs) , ne
... | yes p = let xs , ne = apart-row r v (λ q → apart (λ i → p i , q i)) in (false ∷ xs) , ne

data Formula (n : ℕ) : Type where
  lit : Bool → Formula n
  slot : F.Fin n → Formula n
  branch : Formula n → Formula n → Formula n → Formula n

run : ∀ {n} → Formula n → (F.Fin n → Bool) → Bool
run (lit b) ρ = b
run (slot i) ρ = ρ i
run (branch c l r) ρ = if run c ρ then run l ρ else run r ρ

at-row : ∀ {n} → Formula n → Bits n → Bool
at-row t xs = run t (λ i → index i xs)

normal : ∀ {n} → Formula n → Table Bool n
normal {n} t = tabulate n (at-row t)

rename : ∀ {m n} → (F.Fin m → F.Fin n) → Formula m → Formula n
rename f (lit b) = lit b
rename f (slot j) = slot (f j)
rename f (branch b l r) = branch (rename f b) (rename f l) (rename f r)

rename-sound : ∀ {m n} (f : F.Fin m → F.Fin n) (t : Formula m) (ρ : F.Fin n → Bool) →
  run (rename f t) ρ ≡ run t (λ i → ρ (f i))
rename-sound f (lit _) ρ = refl
rename-sound f (slot _) ρ = refl
rename-sound f (branch b l r) ρ i = if rename-sound f b ρ i then rename-sound f l ρ i else rename-sound f r ρ i

reify : (n : ℕ) → Table Bool n → Formula n
reify zero b = lit b
reify (suc n) (l , r) = branch (slot F.zero) (rename F.suc (reify n l)) (rename F.suc (reify n r))

reify-sound : ∀ {n} (t : Table Bool n) (xs : Bits n) → at-row (reify n t) xs ≡ entry t xs
reify-sound t [] = refl
reify-sound {suc n} (l , r) (true ∷ xs) =
  rename-sound F.suc (reify n l) (λ i → index i (true ∷ xs)) ∙ reify-sound l xs
reify-sound {suc n} (l , r) (false ∷ xs) =
  rename-sound F.suc (reify n r) (λ i → index i (false ∷ xs)) ∙ reify-sound r xs

fixed : ∀ {n} (t : Table Bool n) → normal (reify n t) ≡ t
fixed {n} t = table-ext {n = n} (normal (reify n t)) t
  (λ xs → tabulate-β (at-row (reify n t)) xs ∙ reify-sound t xs)

-- Coverage is deliberately stated constructively. It asks for no witness
-- extractor from a double negation and imposes no decidability on Env.
module Observed {ℓ n} (Env : Type ℓ) (observe : Env → Bits n) where
  Dense = (xs : Bits n) → ¬ ¬ (Σ[ γ ∈ Env ] observe γ ≡ xs)

  Reflects = (s t : Formula n) → ((γ : Env) → at-row s (observe γ) ≡ at-row t (observe γ)) →
             normal s ≡ normal t

  abstract
    dense-reflects : Dense → Reflects
    dense-reflects dense s t agree = table-ext {n = n} (normal s) (normal t) λ xs →
      tabulate-β (at-row s) xs ∙ point xs ∙ sym (tabulate-β (at-row t) xs)
      where
      point : (xs : Bits n) → at-row s xs ≡ at-row t xs
      point xs with at-row s xs ≟ at-row t xs
      ... | yes p = p
      ... | no apart = Empty.rec (dense xs λ { (γ , here) →
        apart (sym (cong (at-row s) here) ∙ agree γ ∙ cong (at-row t) here) })

  indicator : Bits n → Bits n → Bool
  indicator xs ys with discreteA→discreteVecA _≟_ n xs ys
  ... | yes _ = true
  ... | no _ = false

  hit : (xs : Bits n) → indicator xs xs ≡ true
  hit xs with discreteA→discreteVecA _≟_ n xs xs
  ... | yes _ = refl
  ... | no bad = Empty.rec (bad refl)

  miss : (xs ys : Bits n) → ¬ (xs ≡ ys) → indicator xs ys ≡ false
  miss xs ys apart with discreteA→discreteVecA _≟_ n xs ys
  ... | yes p = Empty.rec (apart p)
  ... | no _ = refl

  -- A missing row's indicator and the always-false formula agree at every
  -- actual environment. Reflection would nevertheless identify their two
  -- different entries at that row.
  reflects-dense : Reflects → Dense
  reflects-dense reflect xs absent = true≢false (sym (delta-sound xs ∙ hit xs) ∙ contrad)
    where
    delta = reify n (tabulate n (indicator xs))
    delta-sound : (ys : Bits n) → at-row delta ys ≡ indicator xs ys
    delta-sound ys = reify-sound (tabulate n (indicator xs)) ys ∙ tabulate-β (indicator xs) ys
    agree : (γ : Env) → at-row delta (observe γ) ≡ false
    agree γ = delta-sound (observe γ) ∙ miss xs (observe γ) (λ p → absent (γ , sym p))
    contrad : at-row delta xs ≡ false
    contrad = sym (tabulate-β (at-row delta) xs)
            ∙ cong (λ t → entry {A = Bool} t xs) (reflect delta (lit false) agree)
            ∙ tabulate-β (at-row (lit false)) xs

  reflection-criterion : (Reflects → Dense) × (Dense → Reflects)
  reflection-criterion = reflects-dense , dense-reflects

module For {ℓ m} (Name : Type ℓ) (Edge : Name → Name → Type ℓ)
  (ground : ReflectedRelationBase.Over.Ground Name Edge m) where
  module D = ReflectedGuardedModel.For Name Edge ground
  module E = D.E
  module G = D.G
  module M = D.M
  module B = D.B
  module S = G.O.S

  Slots : S.Con → ℕ → Type ℓ
  Slots Γ n = Vec (G.Test Γ) n

  read : ∀ {Γ n} → Slots Γ n → M.Env Γ → Bits n
  read [] γ = []
  read (t ∷ ts) γ = B.test t γ ∷ read ts γ

  instantiate : ∀ {Γ n} → Slots Γ n → Formula n → G.Formula Γ
  instantiate ts (lit b) = G.lit b
  instantiate ts (slot i) = G.atom (index i ts)
  instantiate ts (branch b l r) = G.if′ (instantiate ts b) (instantiate ts l) (instantiate ts r)

  projection : ∀ {Γ n} (i : F.Fin n) (ts : Slots Γ n) (γ : M.Env Γ) →
    B.test (index i ts) γ ≡ index i (read ts γ)
  projection i [] γ = Empty.rec i
  projection i (t ∷ ts) γ with i
  ... | F.zero = refl
  ... | F.suc j = projection j ts γ

  choose-if : ∀ {u} {A : Type u} (b : Bool) (l r : A) → G.choose b l r ≡ (if b then l else r)
  choose-if true  l r = refl
  choose-if false l r = refl

  actual : ∀ {Γ n} (ts : Slots Γ n) (f : Formula n) (γ : M.Env Γ) →
    B.truth (instantiate ts f) γ ≡ at-row f (read ts γ)
  actual ts (lit _) γ = refl
  actual ts (slot i) γ = projection i ts γ
  actual ts (branch b l r) γ =
    choose-if (B.truth (instantiate ts b) γ) _ _ ∙
    (λ i → if actual ts b γ i then actual ts l γ i else actual ts r γ i)

  canonical-sound : ∀ {Γ n} (ts : Slots Γ n) (f : Formula n) (γ : M.Env Γ) →
    B.truth (instantiate ts f) γ ≡ entry (normal f) (read ts γ)
  canonical-sound ts f γ = actual ts f γ ∙ sym (tabulate-β (at-row f) (read ts γ))

  module Basis {Γ n} (ts : Slots Γ n) where
    module Rows = Observed (M.Env Γ) (read ts)

    EnvironmentReflects = (f g : Formula n) →
      ((γ : M.Env Γ) → B.truth (instantiate ts f) γ ≡ B.truth (instantiate ts g) γ) → normal f ≡ normal g

    reflects-iff : (EnvironmentReflects → Rows.Dense) × (Rows.Dense → EnvironmentReflects)
    fst reflects-iff compare = Rows.reflects-dense λ f g agree →
      compare f g (λ γ → actual ts f γ ∙ agree γ ∙ sym (actual ts g γ))
    snd reflects-iff dense f g agree = Rows.dense-reflects dense f g
      (λ γ → sym (actual ts f γ) ∙ agree γ ∙ actual ts g γ)

    Agree : Formula n → Formula n → Type m
    Agree f g = (γ : M.Env Γ) → B.truth (instantiate ts f) γ ≡ B.truth (instantiate ts g) γ

    sound : ∀ {f g} → normal f ≡ normal g → Agree f g
    sound {f} {g} p γ = canonical-sound ts f γ ∙ cong (λ t → entry {A = Bool} t (read ts γ)) p
                      ∙ sym (canonical-sound ts g γ)

    decide : Rows.Dense → (f g : Formula n) → Dec (Agree f g)
    decide dense f g with table-discrete n (normal f) (normal g)
    ... | yes p = yes (sound {f} {g} p)
    ... | no bad = no (λ agree → bad (snd reflects-iff dense f g agree))

    -- With an actual section we can return a concrete offending environment.
    separate : ((xs : Bits n) → Σ[ γ ∈ M.Env Γ ] read ts γ ≡ xs) →
      (f g : Formula n) → ¬ (normal f ≡ normal g) →
      Σ[ γ ∈ M.Env Γ ] ¬ (B.truth (instantiate ts f) γ ≡ B.truth (instantiate ts g) γ)
    separate section f g apart with apart-row (normal f) (normal g) apart
    ... | xs , ne with section xs
    ... | γ , found = γ , λ same → ne
      (sym (cong (entry (normal f)) found) ∙ sym (canonical-sound ts f γ) ∙ same
       ∙ canonical-sound ts g γ ∙ cong (entry (normal g)) found)

  -- Terminals may be effectful, answer-dependent residents. The compiled
  -- tests choose one before any terminal executes.
  compile : ∀ {Γ x n} → Slots Γ n → Table (E.Tree Γ x) n → E.Tree Γ x
  compile [] t = t
  compile (b ∷ bs) t = E.case′ b (compile bs (fst t)) (compile bs (snd t))

  compile-correct : ∀ {Γ x n} (ts : Slots Γ n) (t : Table (E.Tree Γ x) n) (γ : M.Env Γ) →
    D.eval (compile ts t) γ ≡ D.eval (entry t (read ts γ)) γ
  compile-correct [] t γ = refl
  compile-correct (b ∷ bs) t γ with B.test b γ
  ... | true  = compile-correct bs (fst t) γ
  ... | false = compile-correct bs (snd t) γ

  first second : Formula 2
  first = slot F.zero
  second = slot (F.suc F.zero)

  duplicates-agree : ∀ {Γ} (t : G.Test Γ) (γ : M.Env Γ) →
    B.truth (instantiate (t ∷ t ∷ []) first) γ ≡ B.truth (instantiate (t ∷ t ∷ []) second) γ
  duplicates-agree t γ = refl

  duplicate-tables-apart : ¬ (normal first ≡ normal second)
  duplicate-tables-apart p = true≢false (cong (λ t → entry {A = Bool} t (true ∷ false ∷ [])) p)

  duplicates-fail : ∀ {Γ} (t : G.Test Γ) → ¬ (Basis.EnvironmentReflects (t ∷ t ∷ []))
  duplicates-fail t reflect = duplicate-tables-apart (reflect first second (duplicates-agree t))

  -- Fresh independent Boolean declarations provide actual witnesses, given a
  -- base environment. Every slot's earlier observation follows its drop.
  Context : S.Con → ℕ → S.Con
  Context Γ zero = Γ
  Context Γ (suc n) = Context Γ n S.▻ S.bool (Context Γ n)

  fresh : (Γ : S.Con) (n : ℕ) → Slots (Context Γ n) n
  fresh Γ zero = []
  fresh Γ (suc n) = G.variable-test ∷ V.map (λ t → G.rebase t S.drop) (fresh Γ n)

  fill : ∀ {Γ n} → M.Env Γ → Bits n → M.Env (Context Γ n)
  fill γ [] = γ
  fill γ (b ∷ bs) = fill γ bs , lift b

  read-rebase : ∀ {Γ Δ n} (ts : Slots Γ n) (σ : S.Sub Δ Γ) (δ : M.Env Δ) →
    read (V.map (λ t → G.rebase t σ) ts) δ ≡ read ts (M.env σ δ)
  read-rebase [] σ δ = refl
  read-rebase (t ∷ ts) σ δ i = B.test-natural t σ δ i ∷ read-rebase ts σ δ i

  fill-correct : ∀ {Γ n} (γ : M.Env Γ) (xs : Bits n) → read (fresh Γ n) (fill γ xs) ≡ xs
  fill-correct γ [] = refl
  fill-correct {Γ} {suc n} γ (b ∷ bs) =
    cong (b ∷_) (read-rebase (fresh Γ n) S.drop (fill γ bs , lift b) ∙ fill-correct γ bs)

  fresh-reflects : ∀ {Γ n} (γ : M.Env Γ) → Basis.EnvironmentReflects (fresh Γ n)
  fresh-reflects {Γ} {n} γ = snd (Basis.reflects-iff (fresh Γ n))
    (λ xs deny → deny (fill γ xs , fill-correct γ xs))
