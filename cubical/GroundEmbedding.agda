{-# OPTIONS --cubical --safe --guardedness #-}
module GroundEmbedding where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List; []; _∷_)
import ResidentLanguage

-- These six forms and their numeric erasure follow rc_term / rc_eval.
-- This module shares their mathematical presentation with HOL4. No HOL
-- derivations or native wire encodings are imported into the Agda kernel.
data Expr : Type where
  var lit : ℕ → Expr
  add letIn : Expr → Expr → Expr
  known : ℕ → ℕ → ℕ → Expr
  seal : Expr → Expr → Expr → Expr

Valuation = ℕ → ℕ

push : ℕ → Valuation → Valuation
push v e zero = v
push v e (suc i) = e i

eval : Valuation → Expr → ℕ
eval e (var i) = e i
eval e (lit n) = n
eval e (add a b) = eval e a + eval e b
eval e (letIn a b) = eval (push (eval e a) e) b
eval e (known r q t) = t
eval e (seal r q p) = eval e p

data Sort : Type where
  number : Sort
  ground : ℕ → ℕ → Sort

Lookup : List Sort → ℕ → Sort → Type
Lookup [] i t = ⊥
Lookup (s ∷ ss) zero t = s ≡ t
Lookup (s ∷ ss) (suc i) t = Lookup ss i t

data Output : Type where scalar receipt : Output
data Code : Output → Type where
  returnN : Expr → Code scalar
  returnG : Expr → Expr → Expr → Code receipt
  await : ∀ {o} → Expr → Expr → Code o → Code o

data Name : Type where
  num : ℕ → Name
  row : ℕ → ℕ → Name
  current : Name

module Ground (J : ℕ → ℕ → ℕ → Type) where
  Supports : Sort → ℕ → Type
  Supports number _ = Unit
  Supports (ground r q) v = J r q v

  record EnvOK (ss : List Sort) (e : Valuation) : Type where
    field lookupOK : (i : ℕ) (t : Sort) → Lookup ss i t → Supports t (e i)
  open EnvOK

  extendOK : ∀ {ss e t v} → EnvOK ss e → Supports t v → EnvOK (t ∷ ss) (push v e)
  lookupOK (extendOK {v = v} ok good) zero t p = subst (λ t → Supports t v) p good
  lookupOK (extendOK ok good) (suc i) t p = lookupOK ok i t p

  -- A cut-local interpretation of the native typing rules. Dependent
  -- indices here are compared after evaluation in the supplied valuation.
  data Checked (ss : List Sort) (e : Valuation) : Expr → Sort → Type where
    variableT : ∀ {i t} → Lookup ss i t → Checked ss e (var i) t
    literalT : ∀ {n} → Checked ss e (lit n) number
    addT : ∀ {a b} → Checked ss e a number → Checked ss e b number →
           Checked ss e (add a b) number
    letT : ∀ {a b s t} → Checked ss e a s → Checked (s ∷ ss) (push (eval e a) e) b t →
           Checked ss e (letIn a b) t
    knownT : ∀ {r q v} → J r q v → Checked ss e (known r q v) (ground r q)
    sealT : ∀ {r q p} → Checked ss e r number → Checked ss e q number →
            Checked ss e p (ground (eval e r) (eval e q)) →
            Checked ss e (seal r q p) (ground (eval e r) (eval e q))

  sound : ∀ {ss e a t} → Checked ss e a t → EnvOK ss e → Supports t (eval e a)
  sound (variableT {i} {t} p) ok = lookupOK ok i t p
  sound literalT ok = tt
  sound (addT a b) ok = tt
  sound (letT a b) ok = sound b (extendOK ok (sound a ok))
  sound (knownT j) ok = j
  sound (sealT r q p) ok = sound p ok

  -- Each continuation is checked for every grant admitted for that query.
  -- The row class of the new lexical variable is fixed by the prior run.
  data Safe (ss : List Sort) (e : Valuation) : ∀ {o} → Code o → Type where
    pureN : ∀ {a} → Checked ss e a number → Safe ss e (returnN a)
    pureG : ∀ {r q p} → Checked ss e r number → Checked ss e q number →
            Checked ss e p (ground (eval e r) (eval e q)) → Safe ss e (returnG r q p)
    granted : ∀ {o r q} {k : Code o} → Checked ss e r number → Checked ss e q number →
              ((v : ℕ) → J (eval e r) (eval e q) v →
                Safe (ground (eval e r) (eval e q) ∷ ss) (push v e) k) →
              Safe ss e (await r q k)

  F : Name → Type
  F (num _) = Unit
  F (row r q) = Σ[ v ∈ ℕ ] J r q v
  F current = Unit
  module M = ResidentLanguage.Machine Name F (λ x q → x)

  El : Output → Type
  El scalar = Name
  El receipt = Σ Name F

  elT : ∀ {G} o → M.Ty G (λ _ → El o)
  elT scalar = M.name
  elT receipt = M.sigmaT M.name (M.evidence M.top)

  -- Closure-converted data layout. A request stores its key and the
  -- suspended remainder as a function of a checked reply to that key.
  Layout : ∀ {o} → Code o → Type
  Layout {o} (returnN a) = El o
  Layout {o} (returnG r q p) = El o
  Layout (await r q k) = Σ[ n ∈ Name ] (F n → Layout k)

  layoutT : ∀ {o G} (p : Code o) → M.Ty G (λ _ → Layout p)
  layoutT (returnN a) = elT scalar
  layoutT (returnG r q p) = elT receipt
  layoutT (await r q k) = M.sigmaT M.name (M.piT (M.evidence M.top) (layoutT k))

  close : ∀ {ss e o} {p : Code o} → Safe ss e p → EnvOK ss e → Layout p
  close {e = e} (pureN {a} _) ok = num (eval e a)
  close {e = e} (pureG {r} {q} {p} _ _ t) ok = row (eval e r) (eval e q) , eval e p , sound t ok
  close {e = e} (granted {r = r} {q} _ _ k) ok =
    row (eval e r) (eval e q) , λ (v , j) → close (k v j) (extendOK ok j)

  -- Structurally emit actual source constructors, with native calculation
  -- supplied in the typed closure environment. A cut carries authority to
  -- read. This successful-await fragment neither mutates nor changes the cut.
  emit : ∀ {o} (p : Code o) {G} {Γ : M.Con G} {x : G → Name} →
         M.Tm G (λ _ → Name) x → {permit : (g : G) → F (x g)} →
         M.Tm G (λ g → F (x g)) permit → {table : G → Layout p} →
         M.Tm G (λ _ → Layout p) table → M.Body Γ x (λ _ → El o)
  emit (returnN a) cut warrant t = M.finish t
  emit (returnG r q p) cut warrant t = M.finish t
  emit (await r q k) cut warrant t =
    M.demand (M.first t) warrant (M.inst cut M.wk)
      (emit k (M.inst cut M.wk) (M.inst warrant M.wk)
              (M.app (M.inst (M.second t) M.wk) M.top))

  Head = Σ (Unit* {ℓ-zero}) (λ _ → Name)
  Header = Σ Head (λ h → F (snd h))

  imageCtx : ∀ {o} (p : Code o) → M.Con (Σ Header (λ _ → Layout p))
  imageCtx p = M.extend (M.extend (M.extend M.empty M.name) (M.evidence M.top)) (layoutT p)

  image : ∀ {o} (p : Code o) → M.Image (imageCtx p) (λ _ → El o)
  image {o} p = M.archive _ cut (elT o) (emit p cut (M.inst M.top M.wk) M.top)
    where
    cut : M.Tm _ (λ _ → Name) (λ z → snd (fst (fst z)))
    cut = M.inst (M.inst M.top M.wk) M.wk

  install : ∀ {ss e o p} → (d : Safe ss e {o} p) → EnvOK ss e → Σ Header (λ _ → Layout p)
  install d ok = ((tt* , current) , tt) , close d ok

  -- Independent native success traces and values, before closure conversion.
  NativeRun : ∀ {o} → Code o → Valuation → Type
  NativeRun (returnN a) e = Unit*
  NativeRun (returnG r q p) e = Unit*
  NativeRun (await r q k) e = Σ[ v ∈ F (row (eval e r) (eval e q)) ] NativeRun k (push (fst v) e)

  observe : ∀ {ss e o} {p : Code o} → Safe ss e p → EnvOK ss e → NativeRun p e → El o
  observe {e = e} (pureN {a} _) ok _ = num (eval e a)
  observe {e = e} (pureG {r} {q} {p} _ _ t) ok _ = row (eval e r) (eval e q) , eval e p , sound t ok
  observe (granted _ _ k) ok ((v , j) , tail) = observe (k v j) (extendOK ok j) tail

  Supply : ∀ {o} (p : Code o) → Layout p → Type
  Supply (returnN _) t = Unit*
  Supply (returnG _ _ _) t = Unit*
  Supply (await r q k) (n , more) = Σ[ a ∈ F n ] Supply k (more a)

  read : ∀ {o} (p : Code o) (t : Layout p) → Supply p t → El o
  read (returnN _) t _ = t
  read (returnG _ _ _) t _ = t
  read (await r q k) (n , more) (a , rest) = read k (more a) rest

  native : ∀ {ss e o} {p : Code o} (d : Safe ss e p) (ok : EnvOK ss e) →
           NativeRun p e ≡ Supply p (close d ok)
  native (pureN _) ok = refl
  native (pureG _ _ _) ok = refl
  native {e = e} (granted {r = r} {q} _ _ k) ok i = Σ[ a ∈ F (row (eval e r) (eval e q)) ] native (k (fst a) (snd a)) (extendOK ok (snd a)) i

  native-output : ∀ {ss e o} {p : Code o} (d : Safe ss e p) (ok : EnvOK ss e) →
    PathP (λ i → native d ok i → El o) (observe d ok) (read p (close d ok))
  native-output {e = e} (pureN {a} _) ok i ρ = num (eval e a)
  native-output {e = e} (pureG {r} {q} {p} _ _ t) ok i ρ = row (eval e r) (eval e q) , eval e p , sound t ok
  native-output (granted _ _ k) ok i ((v , j) , rest) =
    native-output (k v j) (extendOK ok j) i rest

  emitted : ∀ {o} (p : Code o) {G} {Γ : M.Con G} {x : G → Name}
    (cut : M.Tm G (λ _ → Name) x) {permit : (g : G) → F (x g)}
    (warrant : M.Tm G (λ g → F (x g)) permit) {table : G → Layout p}
    (t : M.Tm G (λ _ → Layout p) table) (g : G) →
    Supply p (table g) ≡ M.Run (emit p {Γ = Γ} cut warrant t) g
  emitted (returnN a) cut w t g = refl
  emitted (returnG r q p) cut w t g = refl
  emitted (await r q k) {Γ = Γ} cut w {table = table} t g i =
    Σ[ a ∈ F (fst (table g)) ]
      emitted k {Γ = M.extend Γ (M.evidence (M.first t))}
        (M.inst cut M.wk) (M.inst w M.wk) (M.app (M.inst (M.second t) M.wk) M.top) (g , a) i

  emitted-output : ∀ {o} (p : Code o) {G} {Γ : M.Con G} {x : G → Name}
    (cut : M.Tm G (λ _ → Name) x) {permit : (g : G) → F (x g)}
    (warrant : M.Tm G (λ g → F (x g)) permit) {table : G → Layout p}
    (t : M.Tm G (λ _ → Layout p) table) (g : G) →
    PathP (λ i → emitted p {Γ = Γ} cut warrant t g i → El o)
      (read p (table g)) (M.result (emit p {Γ = Γ} cut warrant t) g)
  emitted-output (returnN a) cut w {table = table} t g i _ = table g
  emitted-output (returnG r q p) cut w {table = table} t g i _ = table g
  emitted-output (await r q k) {Γ = Γ} cut w t g i (a , rest) =
    emitted-output k {Γ = M.extend Γ (M.evidence (M.first t))}
      (M.inst cut M.wk) (M.inst w M.wk) (M.app (M.inst (M.second t) M.wk) M.top) (g , a) i rest

  -- The graph comprises the whole dependent run type and its result
  -- observer. A path of these pairs relates tickets and their row evidence,
  -- not merely vectors of numerals or an equality of returned numbers.
  native-image : ∀ {ss e o} {p : Code o} (d : Safe ss e p) (ok : EnvOK ss e) →
    Path (Σ[ R ∈ Type ] (R → El o)) (NativeRun p e , observe d ok)
       (M.Run (M.body (image p)) (install d ok) , M.result (M.body (image p)) (install d ok))
  native-image {p = p} d ok =
    (λ i → native d ok i , native-output d ok i) ∙
    (λ i → emitted p {Γ = imageCtx p} cut w M.top (install d ok) i ,
           emitted-output p {Γ = imageCtx p} cut w M.top (install d ok) i)
    where
    cut = M.inst (M.inst M.top M.wk) M.wk
    w = M.inst M.top M.wk

  runs-equivalent : ∀ {ss e o} {p : Code o} (d : Safe ss e p) (ok : EnvOK ss e) →
     NativeRun p e ≃ M.Run (M.body (image p)) (install d ok)
  runs-equivalent d ok = pathToEquiv (cong fst (native-image d ok))

  -- Symbolic types and lexical substitution mirror rc_ty, rc_ren and rc_sub.
  -- Consequently the caller can supply an open derivation once, before any
  -- particular installation environment or future reply has been chosen.
  data Ty : Type where
    nat : Ty
    fact : Expr → Expr → Ty

  at : Valuation → Ty → Sort
  at e nat = number
  at e (fact r q) = ground (eval e r) (eval e q)

  up : (ℕ → ℕ) → ℕ → ℕ
  up f zero = zero
  up f (suc i) = suc (f i)

  rename : (ℕ → ℕ) → Expr → Expr
  rename f (var i) = var (f i)
  rename f (lit n) = lit n
  rename f (add a b) = add (rename f a) (rename f b)
  rename f (letIn a b) = letIn (rename f a) (rename (up f) b)
  rename f (known r q p) = known r q p
  rename f (seal r q p) = seal (rename f r) (rename f q) (rename f p)

  rise : (ℕ → Expr) → ℕ → Expr
  rise s zero = var zero
  rise s (suc i) = rename suc (s i)

  replace : (ℕ → Expr) → Expr → Expr
  replace s (var i) = s i
  replace s (lit n) = lit n
  replace s (add a b) = add (replace s a) (replace s b)
  replace s (letIn a b) = letIn (replace s a) (replace (rise s) b)
  replace s (known r q p) = known r q p
  replace s (seal r q p) = seal (replace s r) (replace s q) (replace s p)

  traverseTy : (Expr → Expr) → Ty → Ty
  traverseTy f nat = nat
  traverseTy f (fact r q) = fact (f r) (f q)

  weaken = traverseTy (rename suc)
  single : Expr → ℕ → Expr
  single a zero = a
  single a (suc i) = var i

  underlet : Expr → Ty → Ty
  underlet a = traverseTy (replace (single a))

  eval-rename : (a : Expr) (f : ℕ → ℕ) (e d : Valuation) →
    ((i : ℕ) → d (f i) ≡ e i) → eval d (rename f a) ≡ eval e a
  eval-rename (var i) f e d h = h i
  eval-rename (lit n) f e d h = refl
  eval-rename (add a b) f e d h i = eval-rename a f e d h i + eval-rename b f e d h i
  eval-rename (letIn a b) f e d h =
    eval-rename b (up f) (push (eval e a) e) (push (eval d (rename f a)) d)
      λ { zero → eval-rename a f e d h ; (suc i) → h i }
  eval-rename (known r q p) f e d h = refl
  eval-rename (seal r q p) f e d h = eval-rename p f e d h

  eval-replace : (a : Expr) (s : ℕ → Expr) (e d : Valuation) →
    ((i : ℕ) → eval d (s i) ≡ e i) → eval d (replace s a) ≡ eval e a
  eval-replace (var i) s e d h = h i
  eval-replace (lit n) s e d h = refl
  eval-replace (add a b) s e d h i = eval-replace a s e d h i + eval-replace b s e d h i
  eval-replace (letIn a b) s e d h =
    eval-replace b (rise s) (push (eval e a) e) dext
      λ { zero → eval-replace a s e d h ; (suc i) → eval-rename (s i) suc d dext (λ _ → refl) ∙ h i }
    where dext = push (eval d (replace s a)) d
  eval-replace (known r q p) s e d h = refl
  eval-replace (seal r q p) s e d h = eval-replace p s e d h

  drop : Valuation → Valuation
  drop e i = e (suc i)

  shift-type : (A : Ty) (e : Valuation) → at e (weaken A) ≡ at (drop e) A
  shift-type nat e = refl
  shift-type (fact r q) e i = ground (eval-rename r suc (drop e) e h i) (eval-rename q suc (drop e) e h i)
    where h = λ _ → refl

  open-type : (A : Ty) (x : Expr) (e : Valuation) → at e (underlet x A) ≡ at (push (eval e x) e) A
  open-type nat x e = refl
  open-type (fact r q) x e i = ground (eval-replace r (single x) ext e beta i)
                                      (eval-replace q (single x) ext e beta i)
    where
    ext = push (eval e x) e
    beta : (j : ℕ) → eval e (single x j) ≡ ext j
    beta zero = refl
    beta (suc j) = refl

  telescope : List Ty → Valuation → List Sort
  telescope [] e = []
  telescope (A ∷ Γ) e = at (drop e) A ∷ telescope Γ (drop e)

  Ref : List Ty → ℕ → Ty → Type
  Ref [] i A = ⊥
  Ref (T ∷ Γ) zero A = weaken T ≡ A
  Ref (_ ∷ Γ) (suc i) A = Σ[ B ∈ Ty ] Σ[ _ ∈ Ref Γ i B ] (weaken B ≡ A)

  ref : (Γ : List Ty) (i : ℕ) (A : Ty) (e : Valuation) →
    Ref Γ i A → Lookup (telescope Γ e) i (at e A)
  ref [] i A e ()
  ref (T ∷ Γ) zero A e p = sym (shift-type T e) ∙ cong (at e) p
  ref (T ∷ Γ) (suc i) A e (B , h , p) =
    subst (Lookup (telescope Γ (drop e)) i) (sym (shift-type B e) ∙ cong (at e) p) (ref Γ i B (drop e) h)

  data Has (Γ : List Ty) : Expr → Ty → Type where
    RVar : ∀ {i A} → Ref Γ i A → Has Γ (var i) A
    RLit : ∀ {n} → Has Γ (lit n) nat
    RAdd : ∀ {a b} → Has Γ a nat → Has Γ b nat → Has Γ (add a b) nat
    RKnown : ∀ {r q v} → J r q v → Has Γ (known r q v) (fact (lit r) (lit q))
    RSeal : ∀ {r q p} → Has Γ r nat → Has Γ q nat → Has Γ p (fact r q) → Has Γ (seal r q p) (fact r q)
    RLet : ∀ {a b A B} → Has Γ a A → Has (A ∷ Γ) b B → Has Γ (letIn a b) (underlet a B)

  specialise : ∀ {Γ t A} → Has Γ t A → (e : Valuation) → Checked (telescope Γ e) e t (at e A)
  specialise {Γ} (RVar {i} {A} h) e = variableT (ref Γ i A e h)
  specialise RLit e = literalT
  specialise (RAdd a b) e = addT (specialise a e) (specialise b e)
  specialise (RKnown j) e = knownT j
  specialise (RSeal r q p) e = sealT (specialise r e) (specialise q e) (specialise p e)
  specialise {Γ} (RLet {a} {b} {A} {B} x y) e =
    subst (Checked (telescope Γ e) e (letIn a b)) (sym (open-type B a e))
      (letT (specialise x e) (specialise y (push (eval e a) e)))

  data Program (Γ : List Ty) : ∀ {o} → Code o → Type where
    CReturnN : ∀ {t} → Has Γ t nat → Program Γ (returnN t)
    CReturnG : ∀ {r q t} → Has Γ r nat → Has Γ q nat → Has Γ t (fact r q) → Program Γ (returnG r q t)
    CBindAwait : ∀ {o r q} {k : Code o} → Has Γ r nat → Has Γ q nat →
                 Program (fact r q ∷ Γ) k → Program Γ (await r q k)

  check-at : ∀ {o Γ} {p : Code o} → Program Γ p → (e : Valuation) → Safe (telescope Γ e) e p
  check-at (CReturnN t) e = pureN (specialise t e)
  check-at (CReturnG r q t) e = pureG (specialise r e) (specialise q e) (specialise t e)
  check-at (CBindAwait r q k) e =
    granted (specialise r e) (specialise q e) (λ v j → check-at k (push v e))

  compile-correct : ∀ {o Γ} {p : Code o} (π : Program Γ p) (e : Valuation) (env : EnvOK (telescope Γ e) e) →
    Path (Σ[ R ∈ Type ] (R → El o)) (NativeRun p e , observe (check-at π e) env)
       (M.Run (M.body (image p)) (install (check-at π e) env) ,
        M.result (M.body (image p)) (install (check-at π e) env))
  compile-correct π e env = native-image (check-at π e) env
