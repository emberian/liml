{-# OPTIONS --cubical --safe --guardedness #-}
module PureWeakNormalization where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; zero-≤; ≤-refl; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc; <-+k; <-wellfounded)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Induction.WellFounded using (Acc; acc)

-- Constructor trees retain every explicit source field, including motives,
-- quoted telescopes, and path witnesses. Host semantic indices are erased.
mutual
  data Context : Type where
    empty : Context
    extend : Context → Ty → Context
  data Ty : Type where
    name boolT : Ty
    evidence : Term → Ty
    piT sigmaT : Ty → Ty → Ty
    pathT : Ty → Term → Term → Ty
    codeT : Context → Ty → Ty
    tyInst : Ty → Sub → Ty
  data Term : Type where
    top trueT falseT : Term
    ifT : Ty → Term → Term → Term → Term
    lam : Ty → Term → Term
    app : Term → Term → Term
    pair : Ty → Term → Term → Term
    first second pathRefl pathSym : Term → Term
    pathThen : Term → Term → Term
    coe coeSquare : Ty → Term → Term → Term
    box : Context → Term → Term
    splice inst : Term → Sub → Term
  data Sub : Type where
    ident forget wk : Sub
    cons : Sub → Term → Sub
    after : Sub → Sub → Sub

liftSub : Sub → Sub
liftSub σ = cons (after σ wk) top

-- Only the subject of explicit instantiation is a congruence position in
-- DependentSyntax.Conv. Accordingly a lambda costs zero at weak head, while
-- an application whose operator is a lambda charges its body. Substitution
-- composition suppresses direct variable lookup until another equation is used.
mutual
  weight : Term → ℕ
  weight (ifT _ trueT yes _) = suc (weight yes)
  weight (ifT _ falseT _ no) = suc (weight no)
  weight (app (lam _ b) a) = suc (suc (weight b + weight a))
  weight (first (pair _ a _)) = suc (weight a)
  weight (second (pair _ _ b)) = suc (weight b)
  weight (splice (box _ b) σ) = suc (suc (weight b + payload σ))
  weight (coe _ (pathRefl _) v) = suc (weight v)
  weight (inst t σ) = suc (weight t + payload σ)
  weight _ = zero

  payload : Sub → ℕ
  payload (cons _ a) = weight a
  payload _ = zero

-- A presentation of single steps by rules. It gives the source simulation a
-- small inductive target. The executable candidate tree realizes each rule.
data Edge : Term → Term → Type where
  betaTrue : ∀ {m a b} → Edge (ifT m trueT a b) a
  betaFalse : ∀ {m a b} → Edge (ifT m falseT a b) b
  betaPi : ∀ {A b x} → Edge (app (lam A b) x) (inst b (cons ident x))
  betaFst : ∀ {B a b} → Edge (first (pair B a b)) a
  betaSnd : ∀ {B a b} → Edge (second (pair B a b)) b
  betaBox : ∀ {Γ b σ} → Edge (splice (box Γ b) σ) (inst b σ)
  betaCoe : ∀ {B x v} → Edge (coe B (pathRefl x) v) v
  instId : ∀ {t} → Edge (inst t ident) t
  instComp : ∀ {t ρ σ} → Edge (inst (inst t ρ) σ) (inst t (after ρ σ))
  instTop : ∀ {ρ a} → Edge (inst top (cons ρ a)) a
  instLam : ∀ {A b σ} → Edge (inst (lam A b) σ) (lam (tyInst A σ) (inst b (liftSub σ)))
  under : ∀ {t u} (σ : Sub) → Edge t u → Edge (inst t σ) (inst u σ)

-- The tree of candidates preserves overlapping reductions. A leaf carries
-- a strict size decrease, independently of which strategy chooses the leaf.
data Options (t : Term) : Type where
  none : Options t
  hit : (u : Term) → Edge t u → weight u < weight t → Options t
  _or_ : Options t → Options t → Options t

infixr 5 _or_

Member : ∀ {n} → Term → Options n → Type
Member u none = ⊥
Member u (hit v _ _) = u ≡ v
Member u (xs or ys) = Member u xs ⊎ Member u ys

congruence : ∀ {t} (σ : Sub) → Options t → Options (inst t σ)
congruence σ none = none
congruence σ (hit u e cost) = hit (inst u σ) (under σ e) (suc-≤-suc (<-+k cost))
congruence σ (xs or ys) = congruence σ xs or congruence σ ys

identity : (t : Term) (σ : Sub) → Options (inst t σ)
identity t ident = hit t instId (suc-≤-suc ≤SumLeft)
identity _ _ = none

composition : (t : Term) (σ : Sub) → Options (inst t σ)
composition (inst t ρ) σ =
  hit (inst t (after ρ σ)) instComp (suc-≤-suc (suc-≤-suc (≤-trans dropped ≤SumLeft)))
  where
  open import Cubical.Data.Nat.Properties using (+-zero)
  dropped : (weight t + 0) ≤ (weight t + payload ρ)
  dropped = subst (_≤ (weight t + payload ρ)) (sym (+-zero _)) ≤SumLeft
composition _ _ = none

variableRule : (t : Term) (σ : Sub) → Options (inst t σ)
variableRule top (cons _ a) = hit a instTop ≤-refl
variableRule _ _ = none

lambdaRule : (t : Term) (σ : Sub) → Options (inst t σ)
lambdaRule (lam A b) σ = hit (lam (tyInst A σ) (inst b (liftSub σ))) instLam (suc-≤-suc zero-≤)
lambdaRule _ _ = none

choices : (t : Term) → Options t
choices (ifT _ trueT yes _) = hit yes betaTrue ≤-refl
choices (ifT _ falseT _ no) = hit no betaFalse ≤-refl
choices (app (lam _ b) a) = hit (inst b (cons ident a)) betaPi ≤-refl
choices (first (pair _ a _)) = hit a betaFst ≤-refl
choices (second (pair _ _ b)) = hit b betaSnd ≤-refl
choices (coe _ (pathRefl _) v) = hit v betaCoe ≤-refl
choices (splice (box _ b) σ) = hit (inst b σ) betaBox ≤-refl
choices (inst t σ) =
  identity t σ or composition t σ or variableRule t σ or lambdaRule t σ or congruence σ (choices t)
choices _ = none

infix 4 _↝_
_↝_ : Term → Term → Type
t ↝ u = Member u (choices t)

indexed-member : ∀ {n} {u} (xs : Options n) (σ : Sub) → Member u xs → Member (inst u σ) (congruence σ xs)
indexed-member none σ ()
indexed-member (hit v _ _) σ e = cong (λ z → inst z σ) e
indexed-member (xs or ys) σ (inl e) = inl (indexed-member xs σ e)
indexed-member (xs or ys) σ (inr e) = inr (indexed-member ys σ e)

under-inst : ∀ {t u} (σ : Sub) → t ↝ u → inst t σ ↝ inst u σ
under-inst {t} σ e = inr (inr (inr (inr (indexed-member (choices t) σ e))))

member-decreases : ∀ {n} {u} (xs : Options n) → Member u xs → weight u < weight n
member-decreases none ()
member-decreases {t} (hit v _ p) e = subst (λ z → weight z < weight t) (sym e) p
member-decreases (xs or ys) (inl p) = member-decreases xs p
member-decreases (xs or ys) (inr p) = member-decreases ys p

decreases : ∀ {t u} → t ↝ u → weight u < weight t
decreases {t} e = member-decreases (choices t) e

-- Accessibility quantifies over every reduction, including competing
-- contractions of instantiation. The returned normal form uses left priority.
strong-normalization : (t : Term) → Acc (λ u v → v ↝ u) t
strong-normalization t = go t (<-wellfounded (weight t))
  where
  go : (t : Term) → Acc _<_ (weight t) → Acc (λ u v → v ↝ u) t
  go t (acc rec) = acc (λ u step → go u (rec (weight u) (decreases {t} step)))

data Star : Term → Term → Type where
  stop : ∀ {t} → Star t t
  step : ∀ {t u v} → t ↝ u → Star u v → Star t v

Normal : Term → Type
Normal t = ∀ u → t ↝ u → ⊥

anyMember : ∀ {n} (xs : Options n) → (Σ[ u ∈ Term ] Member u xs) ⊎ (∀ u → Member u xs → ⊥)
anyMember none = inr (λ _ ())
anyMember (hit v _ p) = inl (v , refl)
anyMember (xs or ys) with anyMember xs
... | inl (v , p) = inl (v , inl p)
... | inr noL with anyMember ys
...   | inl (v , p) = inl (v , inr p)
...   | inr noR = inr (λ u → λ { (inl p) → noL u p ; (inr p) → noR u p })

record Result (t : Term) : Type where
  constructor result
  field
    normal-form : Term
    reductions : Star t normal-form
    normal : Normal normal-form

normalize : (t : Term) → Result t
normalize t = go t (strong-normalization t)
  where
  go : (t : Term) → Acc (λ u v → v ↝ u) t → Result t
  go t (acc rec) with anyMember (choices t)
  ... | inr done = result t stop done
  ... | inl (u , p) with go u (rec u p)
  ...   | result v trace done = result v (step p trace) done

offered : ∀ {t u} → Edge t u → t ↝ u
offered betaTrue = refl
offered betaFalse = refl
offered betaPi = refl
offered betaFst = refl
offered betaSnd = refl
offered betaBox = refl
offered betaCoe = refl
offered instId = inl refl
offered instComp = inr (inl refl)
offered instTop = inr (inr (inl refl))
offered instLam = inr (inr (inr (inl refl)))
offered (under {t} {u} σ p) = under-inst {t} {u} σ (offered p)

-- No spurious leaf can enter a reduction trace. In both directions the
-- endpoint and reindexing depth agree with the generated raw rule.
selected-edge : ∀ {t u} (xs : Options t) → Member u xs → Edge t u
selected-edge none ()
selected-edge {t} (hit v edge _) p = subst (Edge t) (sym p) edge
selected-edge (xs or ys) (inl p) = selected-edge xs p
selected-edge (xs or ys) (inr p) = selected-edge ys p

step-edge : ∀ {t u} → t ↝ u → Edge t u
step-edge {t} = selected-edge (choices t)

-- Reindexing is the only allowed descent into a subterm. Its depth identifies
-- the context in which the named root rule fired.
site : ∀ {t u} → Edge t u → ℕ
site (under _ r) = suc (site r)
site _ = zero

parallel-sites-differ : (u : Term) →
  (instId {t = inst u ident} ≡ under ident (instId {t = u})) → ⊥
parallel-sites-differ u path = znots (cong site path)
  where open import Cubical.Data.Nat.Properties using (znots)
