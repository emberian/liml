{-# OPTIONS --cubical --safe --guardedness #-}
module InternalOperationFiniteFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv; idEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-zero; +-suc)
open import Agda.Builtin.Nat using (_==_; _<_)
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_; if_then_else_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.List.Properties using (++-assoc; map++)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*; rec*)
open import ReplyUniverse using (Words; Fact; fact)
import ReplyUniverseGrowth as Growth
import PureLambdaNormal as L
import PureLambdaDenotation as Den
import ScopedOperation as O
import InternalOperationCode as Code

-- Intrinsic forms of HOL's so_type and sf_type. Reply words are scalar even
-- for a product carrier. The Cantor diagonals enumerate (0,0),(1,0),(0,1),…
data Carrier : Type where
  nat bool : Carrier
  pair : Carrier → Carrier → Carrier

unpair : ℕ → ℕ × ℕ
unpair zero = 0 , 0
unpair (suc n) with unpair n
... | zero , y = suc y , 0
... | suc x , y = x , suc y

tri : ℕ → ℕ
tri zero = 0
tri (suc d) = suc (tri d + d)

pair-word : ℕ × ℕ → ℕ
pair-word (x , y) = tri (x + y) + y

private
  advance : ℕ × ℕ → ℕ × ℕ
  advance (zero , y) = suc y , 0
  advance (suc x , y) = x , suc y

  unpair-step : ∀ n → unpair (suc n) ≡ advance (unpair n)
  unpair-step n with unpair n
  ... | zero , y = refl
  ... | suc x , y = refl

  along : ∀ d → unpair (tri d) ≡ (d , 0) →
    ∀ y x → x + y ≡ d → unpair (tri d + y) ≡ (x , y)
  along d start zero x p = cong unpair (+-zero (tri d)) ∙ start ∙ cong (_, 0) (sym p ∙ +-zero x)
  along d start (suc y) x p = cong unpair (+-suc (tri d) y) ∙ unpair-step (tri d + y)
    ∙ cong advance (along d start y (suc x) (sym (+-suc x y) ∙ p))

  start : ∀ d → unpair (tri d) ≡ (d , 0)
  start zero = refl
  start (suc d) = unpair-step (tri d + d) ∙ cong advance (along d (start d) d zero refl)

unpair-word : ∀ x y → unpair (pair-word (x , y)) ≡ (x , y)
unpair-word x y = along (x + y) (start (x + y)) y x refl

private
  advance-code : ∀ z → pair-word (advance z) ≡ suc (pair-word z)
  advance-code (zero , y) = +-zero (tri (suc y + 0)) ∙ cong tri (+-zero (suc y))
  advance-code (suc x , y) = cong (λ n → tri n + suc y) (+-suc x y) ∙ +-suc (tri (suc (x + y))) y

word-unpair : ∀ n → pair-word (unpair n) ≡ n
word-unpair zero = refl
word-unpair (suc n) = cong pair-word (unpair-step n) ∙ advance-code (unpair n) ∙ cong suc (word-unpair n)

admits : Carrier → ℕ → Bool
admits nat n = true
admits bool n = n < 2
admits (pair a b) n = admits a (fst (unpair n)) and admits b (snd (unpair n))

admits-pair : ∀ a b x y → admits (pair a b) (pair-word (x , y)) ≡ (admits a x and admits b y)
admits-pair a b x y = cong (λ p → admits a (fst p) and admits b (snd p)) (unpair-word x y)

data Column : Type where
  caller branch slot world root method arg answer : Column

index : Column → ℕ
index caller = 0
index branch = 1
index slot = 2
index world = 3
index root = 4
index method = 5
index arg = 6
index answer = 7

Row : Type
Row = Column → ℕ

record Frame : Type where
  constructor at-receipt
  field current : Row
        journal : List Row
open Frame

lookup : ∀ {A : Type} → ℕ → List A → Maybe A
lookup i [] = nothing
lookup zero (x ∷ xs) = just x
lookup (suc i) (x ∷ xs) = lookup i xs

data Sort : Type where number flag : Sort
Val : Sort → Type
Val number = ℕ
Val flag = Bool

data Expr : Sort → Type where
  lit : ℕ → Expr number
  bit : Bool → Expr flag
  argument result : Expr number
  receipt : Column → Expr number
  past : ℕ → Column → Expr number
  add : Expr number → Expr number → Expr number
  equal : ∀ {s} → Expr s → Expr s → Expr flag
  choose : ∀ {s} → Expr flag → Expr s → Expr s → Expr s

bind? : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
bind? nothing f = nothing
bind? (just a) f = f a

same : (s : Sort) → Val s → Val s → Bool
same number = _==_
same flag false b = not b
same flag true b = b

-- Strict SelectExpr evaluates both subprograms. An inactive case, by
-- contrast, can skip an arbitrarily partial evidence subprogram.
eval : ∀ {s} → Expr s → Frame → Maybe (Val s)
eval (lit n) f = just n
eval (bit b) f = just b
eval argument f = just (current f arg)
eval result f = just (current f answer)
eval (receipt k) f = just (current f k)
eval (past i k) f = map-Maybe (λ row → row k) (lookup i (journal f))
eval (add e d) f = bind? (eval e f) λ x → map-Maybe (x +_) (eval d f)
eval (equal {s} e d) f = bind? (eval e f) λ x → map-Maybe (same s x) (eval d f)
eval (choose e a b) f = bind? (eval e f) λ q → bind? (eval a f) λ x →
  map-Maybe (λ y → if q then x else y) (eval b f)

record Case : Type where
  constructor arm
  field label : ℕ
        guard : Expr flag
        site query witness : Expr number
open Case

word : Bool → ℕ
word true = 1
word false = 0

-- Difference lists produce the exact sfw_emit / sfk_row / sfn_result_words
-- prefix. All executable syntax stored by the foreign instruction is data.
emit : ∀ {s} → Expr s → Words → Words
emit (lit n) tail = 0 ∷ n ∷ tail
emit (bit b) tail = 1 ∷ word b ∷ tail
emit argument tail = 2 ∷ tail
emit result tail = 3 ∷ tail
emit (receipt k) tail = 4 ∷ index k ∷ tail
emit (past i k) tail = 5 ∷ i ∷ index k ∷ tail
emit (add a b) tail = 6 ∷ emit a (emit b tail)
emit (equal a b) tail = 7 ∷ emit a (emit b tail)
emit (choose q a b) tail = 8 ∷ emit q (emit a (emit b tail))

type-words : Carrier → Words → Words
type-words nat tail = 0 ∷ tail
type-words bool tail = 1 ∷ tail
type-words (pair a b) tail = 2 ∷ type-words a (type-words b tail)

case-words : List Case → Words
case-words [] = []
case-words (arm n g r q w ∷ cs) = n ∷ emit g (emit r (emit q (emit w (case-words cs))))

fresh-label : ℕ → List Case → Bool
fresh-label n [] = true
fresh-label n (c ∷ cs) = not (n == label c) and fresh-label n cs

unique : List Case → Bool
unique [] = true
unique (c ∷ cs) = fresh-label (label c) cs and unique cs

record Edition : Type where
  constructor edition
  field base : Carrier
        version : ℕ
        cases : List Case
open Edition

Formed : Edition → Type
Formed d = unique (cases d) ≡ true

family-words : Edition → Words
family-words (edition a v cs) = 3 ∷ type-words a (v ∷ length cs ∷ case-words cs)

Slot = ℕ × Fact

one : Case → Frame → Maybe (List Slot)
one (arm n g r q w) f = bind? (eval g f) λ
  { false → just []
  ; true → bind? (eval r f) λ x → bind? (eval q f) λ y →
           map-Maybe (λ z → (n , fact x y z) ∷ []) (eval w f) }

infixr 20 _++?_
_++?_ : ∀ {A : Type} → Maybe (List A) → Maybe (List A) → Maybe (List A)
nothing ++? b = nothing
just xs ++? b = map-Maybe (xs ++_) b

scan : List Case → Frame → Maybe (List Slot)
scan [] f = just []
scan (c ∷ cs) f = one c f ++? scan cs f

++?-assoc : ∀ {A : Type} (a b c : Maybe (List A)) → (a ++? b) ++? c ≡ a ++? (b ++? c)
++?-assoc nothing b c = refl
++?-assoc (just xs) nothing c = refl
++?-assoc (just xs) (just ys) nothing = refl
++?-assoc (just xs) (just ys) (just zs) = cong just (++-assoc xs ys zs)

scan-append : ∀ cs ds f → scan (cs ++ ds) f ≡ scan cs f ++? scan ds f
scan-append [] ds f with scan ds f
... | nothing = refl
... | just _ = refl
scan-append (c ∷ cs) ds f = cong (one c f ++?_) (scan-append cs ds f)
  ∙ sym (++?-assoc (one c f) (scan cs f) (scan ds f))

-- Edition growth concerns unaltered program text including guards and case
-- identities. Activation may nevertheless differ between reached receipts.
record Extends (old new : Edition) : Type where
  field same-carrier : base old ≡ base new
        later : (version old < version new) ≡ true
        extra : List Case
        prefix : cases old ++ extra ≡ cases new
        formed : Formed new

extension-scan : ∀ {old new} (g : Extends old new) f →
  scan (cases new) f ≡ scan (cases old) f ++? scan (Extends.extra g) f
extension-scan {old} g f = cong (λ cs → scan cs f) (sym (Extends.prefix g))
  ∙ scan-append (cases old) (Extends.extra g) f

module At {ℓ} (J : ℕ → ℕ → ℕ → Type ℓ) where
  module G = Growth.At J

  Required : Maybe (List Slot) → Type ℓ
  Required slots = G.Can (map-Maybe (map snd) slots)

  split : ∀ a b → Required (a ++? b) ≃ (Required a × Required b)
  split nothing b = isoToEquiv (iso rec* fst (λ h → rec* (fst h)) λ h → rec* h)
  split (just xs) nothing = isoToEquiv (iso rec* snd (λ h → rec* (snd h)) λ h → rec* h)
  split (just xs) (just ys) = pathToEquiv (cong G.All (sym (map++ snd xs ys)))
    ∙ₑ invEquiv (G.append-all (map snd xs) (map snd ys))

  grow : ∀ {old new} (g : Extends old new) f →
    Required (scan (cases new) f) ≃
      (Required (scan (cases old) f) × Required (scan (Extends.extra g) f))
  grow {old} g f = pathToEquiv (cong Required (extension-scan g f))
    ∙ₑ split (scan (cases old) f) (scan (Extends.extra g) f)

  keep : ∀ {old new} (g : Extends old new) f →
    Required (scan (cases new) f) → Required (scan (cases old) f)
  keep g f h = fst (fst (grow g f) h)

  residual : ∀ {old new} (g : Extends old new) f (paid : Required (scan (cases old) f)) →
    fiber (keep g f) paid ≃ Required (scan (Extends.extra g) f)
  residual g f paid = Σ-cong-equiv-fst {B = λ h → fst h ≡ paid} (grow g f)
    ∙ₑ invEquiv (fiberProjEquiv _ _ paid)

-- The receiving vat pins a request (the address fields plus its argument)
-- and admits the candidate and reached journal by replay. A mount supplies
-- that independent admission judgment and the current policy for each fact.
-- W can retain higher clock paths independently of the finite wire data.
header : Row → Words
header row = row caller ∷ row branch ∷ row slot ∷ row world ∷ row root ∷ row method ∷ []

record Instruction (Γ : L.Ctx) : Type where
  constructor check-family
  field specification : Edition
        request-cut : L.Var Γ L.key
        sent returned : L.Var Γ L.ticket

code : Edition → Code.OpCode Instruction (L.∅ L.▻ L.key)
code d = Code.desc Code.scalar Code.scalar (L.var (L.vs (L.vs (L.vs L.vz))))
  (Code.foreign (check-family d (L.vs (L.vs (L.vs L.vz))) (L.vs (L.vs L.vz)) (L.vs L.vz)))

module Receiver (W : Type) (view : W → Frame) (Admitted : W → Type)
  (Justice : W → ℕ → ℕ → ℕ → Type) where
  module D = Den.Model W ℕ
  module Local (z : W) = At (Justice z)

  Aligned : W → W → ℕ → ℕ → Type
  Aligned w z a r = (header (current (view w)) ≡ header (current (view z)))
    × (a ≡ current (view z) arg) × (r ≡ current (view z) answer) × Admitted z

  Header : Edition → ℕ → Type
  Header d r = Formed d × (admits (base d) r ≡ true)

  Gate : Edition → W → W → ℕ → ℕ → Type
  Gate d w z a r = Header d r × (Aligned w z a r × Local.Required z (scan (cases d) (view z)))

  basis : Code.Basis W ℕ Instruction
  Code.Basis.Answers basis w n = Unit*
  Code.Basis.Trace basis n x y = x ≡ y
  Code.Basis.route basis n x y p = p
  Code.Basis.read-law basis (check-family d src av rv) δ target z p = Gate d (δ src) z (δ av) (δ rv)

  module Read = Code.Decode W ℕ basis

  closed : W → D.Env (L.∅ L.▻ L.key)
  closed v = D.extend (λ ()) v

  operation : Edition → W → O.Operation W
  operation d target = Read.operation (code d) (closed target)

  computation : ∀ d target w a r z (p : target ≡ z) →
    O.Operation.Law (operation d target) w (a , tt*) (r , tt*) z p ≡ Gate d w z a r
  computation _ _ _ _ _ _ _ = refl

  private
    open import Cubical.Data.Bool.Properties using (isSetBool)
    open import Cubical.Data.Sigma using (Σ-cong-equiv)
    open import Cubical.Foundations.Equiv using (propBiimpl→Equiv)
    open import Cubical.Foundations.HLevels using (isProp×)

    align-header : ∀ {old new} (g : Extends old new) → Formed old → ∀ r → Header new r ≃ Header old r
    align-header {old} {new} g wf r = propBiimpl→Equiv
      (isProp× (isSetBool _ _) (isSetBool _ _)) (isProp× (isSetBool _ _) (isSetBool _ _))
      (λ h → wf , subst (λ b → admits b r ≡ true) (sym (Extends.same-carrier g)) (snd h))
      (λ h → Extends.formed g , subst (λ b → admits b r ≡ true) (Extends.same-carrier g) (snd h))

    assoc4 : ∀ {A B C R : Type} → (A × (B × (C × R))) ≃ ((A × (B × C)) × R)
    assoc4 = isoToEquiv (iso (λ { (a , b , c , d) → (a , b , c) , d })
                             (λ { ((a , b , c) , d) → a , b , c , d }) (λ _ → refl) (λ _ → refl))

    through : ∀ {A R : Type} {B : A → Type} → (Σ A λ a → B a × R) ≃ (Σ A B × R)
    through = isoToEquiv (iso (λ { (a , b , d) → (a , b) , d })
                              (λ { ((a , b) , d) → a , b , d }) (λ _ → refl) (λ _ → refl))

  Added : ∀ {old new} → Extends old new → W → Type
  Added g z = Local.Required z (scan (Extends.extra g) (view z))

  grow-gate : ∀ {old new} (g : Extends old new) → Formed old → ∀ w z a r →
    Gate new w z a r ≃ (Gate old w z a r × Added g z)
  grow-gate g wf w z a r = Σ-cong-equiv (align-header g wf r)
    (λ _ → Σ-cong-equiv-snd λ _ → Local.grow z g (view z)) ∙ₑ assoc4

  -- The restored receipt keeps its particular raw answer, path to the cut,
  -- request alignment and outer replay evidence. Only the appended case
  -- programs produce the extra extension data.
  grow-return : ∀ {old new} (g : Extends old new) → Formed old → ∀ target w a z →
    O.atEnd (operation new target) w a z ≃ (O.atEnd (operation old target) w a z × Added g z)
  grow-return g wf target w a z =
    Σ-cong-equiv-snd (λ r → Σ-cong-equiv-snd (λ p → grow-gate g wf w z (fst a) (fst r)) ∙ₑ through)
    ∙ₑ through

  restrict : ∀ {old new} (g : Extends old new) → Formed old → ∀ target w a z →
    O.atEnd (operation new target) w a z → O.atEnd (operation old target) w a z
  restrict g wf target w a z full = fst (fst (grow-return g wf target w a z) full)

  return-residual : ∀ {old new} (g : Extends old new) (wf : Formed old) target w a z
    (saved : O.atEnd (operation old target) w a z) →
    fiber (restrict g wf target w a z) saved ≃ Added g z
  return-residual g wf target w a z saved =
    Σ-cong-equiv-fst {B = λ h → fst h ≡ saved} (grow-return g wf target w a z)
    ∙ₑ invEquiv (fiberProjEquiv _ _ saved)

-- The numeric checker only needs the first occurrence of each ground claim.
-- Its adequacy for witnesses of arbitrary homotopy type has an exact bound.
module Dedup where
  open import Cubical.Foundations.Prelude hiding (fill)
  open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Foundations.HLevels using (isProp×)
  open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
  open import Cubical.Data.Empty.Base using (⊥; rec)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Unit using (Unit; Unit*; tt; tt*; isPropUnit*)
  open import Cubical.Data.Bool using (Bool; true; false; false≢true)
  open import Cubical.Data.Nat using (ℕ; discreteℕ)
  open import Cubical.Data.List.Base using (List; []; _∷_)
  open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
  open import ReplyUniverse using (Fact; fact)
  import ReplyUniverseGrowth as Growth

  fact-equality : (x y : Fact) → Dec (x ≡ y)
  fact-equality (fact r k v) (fact r′ k′ v′)
    with discreteℕ r r′ | discreteℕ k k′ | discreteℕ v v′
  ... | no n | _ | _ = no (λ p → n (cong Fact.root p))
  ... | yes _ | no n | _ = no (λ p → n (cong Fact.key p))
  ... | yes _ | yes _ | no n = no (λ p → n (cong Fact.candidate p))
  ... | yes a | yes b | yes c = yes (λ i → fact (a i) (b i) (c i))

  In : Fact → List Fact → Type
  In x [] = ⊥
  In x (y ∷ ys) = (x ≡ y) ⊎ In x ys

  present? : (x : Fact) (xs : List Fact) → Dec (In x xs)
  present? x [] = no (λ h → h)
  present? x (y ∷ ys) with fact-equality x y
  ... | yes e = yes (inl e)
  ... | no n with present? x ys
  ...   | yes p = yes (inr p)
  ...   | no q = no λ { (inl e) → n e ; (inr p) → q p }

  -- seen is solely the membership cache. Both output logs keep source order.
  firsts-from repeats-from : List Fact → List Fact → List Fact
  firsts-from seen [] = []
  firsts-from seen (x ∷ xs) with present? x seen
  ... | yes _ = firsts-from seen xs
  ... | no _ = x ∷ firsts-from (x ∷ seen) xs
  repeats-from seen [] = []
  repeats-from seen (x ∷ xs) with present? x seen
  ... | yes _ = x ∷ repeats-from seen xs
  ... | no _ = repeats-from (x ∷ seen) xs

  stableNub repeats : List Fact → List Fact
  stableNub = firsts-from []
  repeats = repeats-from []

  data Subsequence : List Fact → List Fact → Type where
    finished : Subsequence [] []
    omit : ∀ {xs ys x} → Subsequence xs ys → Subsequence xs (x ∷ ys)
    retain : ∀ {xs ys x} → Subsequence xs ys → Subsequence (x ∷ xs) (x ∷ ys)

  source-order : ∀ seen xs → Subsequence (firsts-from seen xs) xs
  source-order seen [] = finished
  source-order seen (x ∷ xs) with present? x seen
  ... | yes _ = omit (source-order seen xs)
  ... | no _ = retain (source-order (x ∷ seen) xs)

  lookup-sub : ∀ {x xs ys} → Subsequence xs ys → In x xs → In x ys
  lookup-sub finished ()
  lookup-sub (omit s) p = inr (lookup-sub s p)
  lookup-sub (retain s) (inl p) = inl p
  lookup-sub (retain s) (inr p) = inr (lookup-sub s p)

  private
    step-seen : ∀ {a b seen more} → In a (b ∷ seen) ⊎ In a more → In a seen ⊎ In a (b ∷ more)
    step-seen (inl (inl p)) = inr (inl p)
    step-seen (inl (inr p)) = inl p
    step-seen (inr p) = inr (inr p)

  covers : ∀ a seen xs → In a xs → In a seen ⊎ In a (firsts-from seen xs)
  covers a seen [] ()
  covers a seen (x ∷ xs) p with present? x seen
  ... | yes was = take p
    where
    take : In a (x ∷ xs) → In a seen ⊎ In a (firsts-from seen xs)
    take (inl e) = inl (subst (λ y → In y seen) (sym e) was)
    take (inr rest) = covers a seen xs rest
  ... | no _ = take p
    where
    take : In a (x ∷ xs) → In a seen ⊎ In a (x ∷ firsts-from (x ∷ seen) xs)
    take (inl e) = inr (inl e)
    take (inr rest) = step-seen {a} {x} {seen} {firsts-from (x ∷ seen) xs} (covers a (x ∷ seen) xs rest)

  first-occurrence : ∀ {a} xs → In a xs → In a (stableNub xs)
  first-occurrence {a} xs p with covers a [] xs p
  ... | inl ()
  ... | inr q = q

  fresh : ∀ a seen xs → In a seen → ¬ In a (firsts-from seen xs)
  fresh a seen [] _ ()
  fresh a seen (x ∷ xs) was with present? x seen
  ... | yes _ = fresh a seen xs was
  ... | no absent = λ { (inl e) → absent (subst (λ y → In y seen) e was)
                      ; (inr q) → fresh a (x ∷ seen) xs (inr was) q }

  Unique : List Fact → Type
  Unique [] = Unit
  Unique (x ∷ xs) = (¬ In x xs) × Unique xs

  no-repeated-firsts : ∀ seen xs → Unique (firsts-from seen xs)
  no-repeated-firsts seen [] = tt
  no-repeated-firsts seen (x ∷ xs) with present? x seen
  ... | yes _ = no-repeated-firsts seen xs
  ... | no _ = fresh x (x ∷ seen) xs (inl refl) , no-repeated-firsts (x ∷ seen) xs

  module Facts {e} (J : ℕ → ℕ → ℕ → Type e) where
    open Growth.At J using (Evidence; All)

    private
      left : {A B C : Type e} → (A × (B × C)) ≃ ((A × B) × C)
      left = isoToEquiv (iso (λ { (a , b , c) → (a , b) , c })
                             (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl))

      right : {A B C : Type e} → (A × (B × C)) ≃ (B × (A × C))
      right = isoToEquiv (iso (λ { (a , b , c) → b , a , c })
                              (λ { (b , a , c) → a , b , c }) (λ _ → refl) (λ _ → refl))

      split : ∀ seen xs → All xs ≃ (All (firsts-from seen xs) × All (repeats-from seen xs))
      split seen [] = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
      split seen (x ∷ xs) with present? x seen
      ... | yes _ = Σ-cong-equiv-snd (λ _ → split seen xs) ∙ₑ right
      ... | no _ = Σ-cong-equiv-snd (λ _ → split (x ∷ seen) xs) ∙ₑ left

    partition : ∀ xs → All xs ≃ (All (stableNub xs) × All (repeats xs))
    partition = split []

    select : ∀ xs → All xs → All (stableNub xs)
    select xs h = fst (fst (partition xs) h)

    extras : ∀ xs (kept : All (stableNub xs)) → fiber (select xs) kept ≃ All (repeats xs)
    extras xs kept =
      Σ-cong-equiv-fst {B = λ h → fst h ≡ kept} (partition xs)
      ∙ₑ invEquiv (fiberProjEquiv (All (stableNub xs)) (λ _ → All (repeats xs)) kept)

    private
      fetch : ∀ x xs → In x xs → All xs → Evidence x
      fetch x [] ()
      fetch x (y ∷ ys) (inl p) (a , _) = subst Evidence (sym p) a
      fetch x (y ∷ ys) (inr p) (_ , b) = fetch x ys p b

      tabulate : ∀ xs → ((x : Fact) → In x xs → Evidence x) → All xs
      tabulate [] table = tt*
      tabulate (x ∷ xs) table = table x (inl refl) , tabulate xs (λ y p → table y (inr p))

      all-prop : ((x : Fact) → isProp (Evidence x)) → ∀ xs → isProp (All xs)
      all-prop prop [] = isPropUnit*
      all-prop prop (x ∷ xs) = isProp× (prop x) (all-prop prop xs)

    refill : ∀ xs → All (stableNub xs) → All xs
    refill xs kept = tabulate xs λ x p → fetch x (stableNub xs) (first-occurrence xs p) kept

    prop-nub : ((x : Fact) → isProp (Evidence x)) → ∀ xs → All xs ≃ All (stableNub xs)
    prop-nub prop xs = isoToEquiv (iso (select xs) (refill xs)
      (λ kept → all-prop prop (stableNub xs) _ kept)
      (λ original → all-prop prop xs _ original))

  module DifferentProofs where
    module D = Facts (λ _ _ _ → Bool)
    entry = fact 1 2 3
    xs = entry ∷ entry ∷ []
    leave clear : Growth.At.All (λ _ _ _ → Bool) xs
    leave = false , true , tt*
    clear = false , false , tt*

    same-first : D.select xs leave ≡ D.select xs clear
    same-first = refl

    different-original : clear ≡ leave → ⊥
    different-original p = false≢true (cong (λ h → fst (snd h)) p)

  -- It already suffices to test the list [x,x] for each possible fact.
  -- This is a criterion on the actual first-occurrence selector.
  module Criterion {e} (J : ℕ → ℕ → ℕ → Type e) where
    open import Cubical.Foundations.Equiv using (isEquiv; isPropIsEquiv; propBiimpl→Equiv; invEq)
    open import Cubical.Foundations.Equiv.Properties using (congEquiv)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    module F = Facts J
    open Growth.At J using (Evidence; All)

    twice : Fact → List Fact
    twice x = x ∷ x ∷ []

    first-only : (x : Fact) (a b c : Evidence x) →
      F.select (twice x) (a , b , tt*) ≡ F.select (twice x) (a , c , tt*)
    first-only x a b c with present? x (x ∷ [])
    ... | no absent = rec (absent (inl refl))
    ... | yes p = refl

    reflect : ((x : Fact) → isEquiv (F.select (twice x))) → (x : Fact) → isProp (Evidence x)
    reflect unique x a b =
      cong (λ u → fst (snd u))
        (invEq (congEquiv {x = a , a , tt*} {y = a , b , tt*} (F.select (twice x) , unique x))
          (first-only x a a b))

    exactly-when : ((x : Fact) → isProp (Evidence x)) ≃ ((xs : List Fact) → isEquiv (F.select xs))
    exactly-when = propBiimpl→Equiv (isPropΠ (λ _ → isPropIsProp))
      (isPropΠ λ xs → isPropIsEquiv (F.select xs))
      (λ prop xs → snd (F.prop-nub prop xs)) (λ good → reflect (λ x → good (twice x)))

-- Transfer from the named scan actually selected by the receipt to the
-- native first-use claim cache, including any proof choices lost to it.
module Selected {ℓ} (J : ℕ → ℕ → ℕ → Type ℓ) where
  module A = At J
  module G = Growth.At J
  module F = Dedup.Facts J

  cache : ∀ cs f slots → scan cs f ≡ just slots →
    A.Required (scan cs f) ≃
      (G.All (Dedup.stableNub (map snd slots)) × G.All (Dedup.repeats (map snd slots)))
  cache cs f slots found = pathToEquiv (cong A.Required found) ∙ₑ F.partition (map snd slots)

  proposition-cache : ((x : Fact) → isProp (G.Evidence x)) →
    ∀ cs f slots → scan cs f ≡ just slots →
    A.Required (scan cs f) ≃ G.All (Dedup.stableNub (map snd slots))
  proposition-cache prop cs f slots found =
    pathToEquiv (cong A.Required found) ∙ₑ F.prop-nub prop (map snd slots)

-- Actual public survey descriptors and chronological native receipts from
-- examples/scoped_family.py. The two primitive runs have the same outer
-- receipt. Evaluating the very same code selects different questions.
module Survey where
  row : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Row
  row c b s w r m a v = λ
    { caller → c ; branch → b ; slot → s ; world → w
    ; root → r ; method → m ; arg → a ; answer → v }

  outer = row 44 0 0 22 0 66 7 88
  west = at-receipt outer (row 22 0 0 33 0 93 7 8 ∷ [])
  east = at-receipt outer (row 22 0 0 33 0 93 9 10 ∷ [])
  initial = arm 41 (bit true) (lit 31) (past 0 answer) result
  extra = arm 52 (bit true) (lit 32) (past 0 answer) (add result (lit 1))
  first = edition nat 0 (initial ∷ [])
  later = edition nat 1 (initial ∷ extra ∷ [])
  growth : Extends first later
  growth = record { same-carrier = refl ; later = refl ; extra = extra ∷ []
                  ; prefix = refl ; formed = refl }

  issued-words : family-words first ≡ 3 ∷ 0 ∷ 0 ∷ 1 ∷ 41 ∷ 1 ∷ 1 ∷ 0 ∷ 31 ∷ 5 ∷ 0 ∷ 7 ∷ 3 ∷ []
  issued-words = refl
  grown-words : family-words later ≡ 3 ∷ 0 ∷ 1 ∷ 2 ∷ 41 ∷ 1 ∷ 1 ∷ 0 ∷ 31 ∷ 5 ∷ 0 ∷ 7 ∷ 3 ∷
    52 ∷ 1 ∷ 1 ∷ 0 ∷ 32 ∷ 5 ∷ 0 ∷ 7 ∷ 6 ∷ 3 ∷ 0 ∷ 1 ∷ []
  grown-words = refl

  western : scan (cases first) west ≡ just ((41 , fact 31 8 88) ∷ [])
  western = refl
  eastern : scan (cases first) east ≡ just ((41 , fact 31 10 88) ∷ [])
  eastern = refl
  refoliated : scan (cases later) west ≡ just ((41 , fact 31 8 88) ∷ (52 , fact 32 8 89) ∷ [])
  refoliated = refl

  module AtVat (admit : Frame → Type) (J : Frame → ℕ → ℕ → ℕ → Type) where
    module V = Receiver Frame (λ f → f) admit J
    -- A particular paid return may contain a chosen path as well as
    -- replay evidence. This equivalence fixes the whole old return.
    new-obligation : ∀ target w a (old : O.atEnd (V.operation first target) w a west) →
      fiber (V.restrict growth refl target w a west) old ≃ J west 32 8 89
    new-obligation target w a old = V.return-residual growth refl target w a west old
      ∙ₑ isoToEquiv (iso fst (_, tt*) (λ _ → refl) (λ _ → refl))

  disabled-skips-missing-read :
    one (arm 1 (bit false) (past 0 root) (lit 0) result) (at-receipt outer []) ≡ just []
  disabled-skips-missing-read = refl

  strict-missing-arm :
    eval (choose (bit true) result (past 0 answer)) (at-receipt outer []) ≡ nothing
  strict-missing-arm = refl
