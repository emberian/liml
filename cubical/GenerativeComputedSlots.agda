{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeComputedSlots where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using ([])
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Agda.Builtin.Equality renaming (_≡_ to _≐_; refl to rfl)
open import PureLambda using (decide-conversion)
import PureLambdaSyntax as L
open import PureLambdaCompare using (module Shape)
open import PureLambdaDiscrete using (tyDiscrete; tySet; varIndex; varIndex-inj)
open import GenerativeRenamingCriterion using (var-injective)
open import GenerativeRenamingReflection using (Injective)
import GenerativeRenamingSurvey as Survey
open import GenerativeAnnotation using (term)
import GenerativeAnnotationTraversal as Tr
import GenerativeMonicRegraft as Mono

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- Finite dependent search over slots of exactly one arity. A failure
-- refutes every witness, even at function or product arity.
private
  Some : {Γ : L.Ctx} {a : L.Ty} → (L.Var Γ a → Type) → Type
  Some P = Σ[ v ∈ _ ] P v

  absent : ∀ {Γ a b} (P : L.Var (Γ L.▻ b) a → Type) → (a ≡ b → ⊥) →
    (Some (λ v → P (L.vs v)) → ⊥) → Some P → ⊥
  absent P different skip (L.vz , _) = different refl
  absent P different skip (L.vs v , x) = skip (v , x)

  exhausted : ∀ {Γ a b} (P : L.Var (Γ L.▻ b) a → Type) →
    ((e : b ≡ a) → P (subst (L.Var (Γ L.▻ b)) e L.vz) → ⊥) →
    (Some (λ v → P (L.vs v)) → ⊥) → Some P → ⊥
  exhausted P none tail (L.vz , x) = none refl (subst P (sym (substRefl {B = L.Var _} L.vz)) x)
  exhausted P none tail (L.vs v , x) = tail (v , x)

  at-head : ∀ {Γ a b} → a ≐ b → (P : L.Var (Γ L.▻ b) a → Type) →
    ((v : _) → Dec (P v)) → (Some (λ v → P (L.vs v)) → ⊥) → Dec (Some P)
  at-head {Γ = Γ} {a} rfl P test skip with test L.vz
  ... | yes p = yes (L.vz , p)
  ... | no q = no (exhausted P (λ e x → q (subst P (head-loop e) x)) skip)
    where
    head-loop : (e : a ≡ a) → subst (L.Var (Γ L.▻ a)) e L.vz ≡ L.vz
    head-loop e = cong (λ z → subst (L.Var (Γ L.▻ a)) z L.vz) (tySet a a e refl) ∙ substRefl {B = L.Var (Γ L.▻ a)} L.vz

  search : (Γ : L.Ctx) (a : L.Ty) (P : L.Var Γ a → Type) → ((v : _) → Dec (P v)) → Dec (Some P)
  search L.∅ a P test = no λ { (() , _) }
  search (Γ L.▻ b) a P test with search Γ a (λ v → P (L.vs v)) (λ v → test (L.vs v))
  ... | yes (v , p) = yes (L.vs v , p)
  ... | no skip with tyDiscrete a b
  ...   | yes e = at-head (Shape.ind e) P test skip
  ...   | no different = no (absent P different skip)

Slot : L.Term Γ a → Type
Slot {Γ} {a} e = Σ[ v ∈ L.Var Γ a ] e L.≈ L.var v

recognize : (e : L.Term Γ a) → Dec (Slot e)
recognize {Γ} {a} e = search Γ a (λ v → e L.≈ L.var v) (λ v → decide-conversion e (L.var v))

unique : (e : L.Term Γ a) (p q : Slot e) → fst p ≡ fst q
unique e (v , left) (w , right) = var-injective v w (L.eq-trans (L.eq-sym left) right)

data Coordinates {Γ Δ : L.Ctx} (σ : Tr.Sub Γ Δ) : Type where
  named : (r : L.Ren Γ Δ) → Mono.Agrees σ r → Coordinates σ
  unnamed : ∀ {a} (v : L.Var Γ a) → (Slot (term (σ v)) → ⊥) → Coordinates σ

private
  extend : L.Ren Γ Δ → L.Var Δ a → L.Ren (Γ L.▻ a) Δ
  extend r w L.vz = w
  extend r w (L.vs v) = r v

  consistent : ∀ {Γ a Δ} (σ : Tr.Sub (Γ L.▻ a) Δ) (r : L.Ren Γ Δ)
    (p : Slot (term (σ L.vz))) → Mono.Agrees (λ v → σ (L.vs v)) r → Mono.Agrees σ (extend r (fst p))
  consistent σ r p tail L.vz = snd p
  consistent σ r p tail (L.vs v) = tail v

coordinates : (Γ : L.Ctx) (σ : Tr.Sub Γ Δ) → Coordinates σ
coordinates L.∅ σ = named (λ ()) (λ ())
coordinates (Γ L.▻ a) σ with recognize (term (σ L.vz))
... | no missing = unnamed L.vz missing
... | yes p with coordinates Γ (λ v → σ (L.vs v))
...   | unnamed v missing = unnamed (L.vs v) missing
...   | named r tail = named (extend r (fst p)) (consistent σ r p tail)

-- A non-coordinate may still induce a monic substitution. When all
-- entries compute coordinates, these two other outcomes are exhaustive.
data Report {Γ Δ : L.Ctx} (σ : Tr.Sub Γ Δ) : Type where
  preserves : (r : L.Ren Γ Δ) → Mono.Agrees σ r → Injective r → Mono.Sub.Monic σ → Report σ
  aliases : ∀ {a} (v w : L.Var Γ a) → (v ≡ w → ⊥) → term (σ v) L.≈ term (σ w) →
    (Mono.Sub.Monic σ → ⊥) → Report σ
  computation : ∀ {a} (v : L.Var Γ a) → (Slot (term (σ v)) → ⊥) → Report σ

inspect : (σ : Tr.Sub Γ Δ) → Report σ
inspect {Γ} σ with coordinates Γ σ
... | unnamed v missing = computation v missing
... | named r q with Survey.scan Γ r
...   | Survey.distinct h = preserves r q inj (Mono.computes-renaming σ r q inj)
  where
  inj : Injective r
  inj v w eq = varIndex-inj (h v w (cong varIndex eq))
...   | Survey.collision v w apart hit = aliases v w apart equal
    (λ mon → apart (var-injective v w (mon [] (L.var v) (L.var w) equal)))
  where
  equal = L.eq-trans (q v) (subst (λ z → L.var z L.≈ term (σ w)) (sym hit) (L.eq-sym (q w)))
