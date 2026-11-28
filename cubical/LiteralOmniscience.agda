{-# OPTIONS --cubical --safe --guardedness #-}
module LiteralOmniscience where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.HLevels using (isSet→)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (notnot; isSetBool)
open import Cubical.Data.Nat.Base using (ℕ; zero)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import LiteralTransport as LT
import PresentedImage

-- The production image presentation at a telescope with one open natural
-- number. All guards below are genuine inhabitants of its indexed Tm.
module Pres = PresentedImage.At ℕ (λ _ → Unit) (λ _ _ → zero)
module M = Pres.M

G : Type
G = Σ (Unit* {ℓ-zero}) (λ _ → ℕ)

Γ : M.Con G
Γ = M.extend M.empty M.name

module S = Pres.Scope Γ (λ _ → zero) (λ _ → M.Flag)

-- Build a family of paths with endpoints Flag, using the identity or the
-- univalent swap independently at each open environment.
twist : Bool → M.Flag ≡ M.Flag
twist false = refl
twist true = ua LT.flipEquiv

bit-along : (b : Bool) → PathP (λ i → twist b i) (lift true) (lift (not b))
bit-along false = refl
bit-along true = LT.value-along

Guards = Σ (G → M.Flag) S.Guard

lit : Guards
lit = _ , M.trueT

guard : (ℕ → Bool) → Guards
guard f = (λ g → lift (not (f (snd g)))) , transport
  (λ i → M.Tm G (λ g → twist (f (snd g)) i) (λ g → bit-along (f (snd g)) i)) M.trueT

all-false = λ (_ : ℕ) → false

guard-base : guard all-false ≡ lit
guard-base i = _ , transportRefl M.trueT i

guard→zeros : (f : ℕ → Bool) → guard f ≡ lit → f ≡ all-false
guard→zeros f p i n = (sym (notnot (f n)) ∙ cong (λ h → not (lower (fst h (tt* , n)))) p) i

zeros→guard : (f : ℕ → Bool) → f ≡ all-false → guard f ≡ lit
zeros→guard f p = cong guard p ∙ guard-base

-- Binary-sequence weak limited omniscience in the all-zero formulation
-- (Cubical.Axiom.Omniscience.WLPO' ℕ).
SequenceWLPO : Type
SequenceWLPO = (f : ℕ → Bool) → Dec (f ≡ all-false)

decide-via : ∀ {u v} {A : Type u} {B : Type v} → (A → B) → (B → A) → Dec A → Dec B
decide-via to from (yes a) = yes (to a)
decide-via to from (no m) = no (λ b → m (from b))

exact-guard-test→WLPO : ((h : Guards) → Dec (h ≡ lit)) → SequenceWLPO
exact-guard-test→WLPO test f = decide-via (guard→zeros f) (zeros→guard f) (test (guard f))

yesBody noBody : S.Raw
yesBody = M.finish M.trueT
noBody = M.finish M.falseT

body : Guards → S.Raw
body h = S.branch (snd h) yesBody noBody

outcome : M.P.Program (λ _ → M.Flag) zero → Bool
outcome (M.P.ret b) = lower b
outcome (M.P.call cmd next) = false

at-env : S.Form → ℕ → Bool
at-env z n = outcome (S.execute z (tt* , n))

branch-behavior : (b : Bool) (n : ℕ) →
  outcome (M.denote (S.arms yesBody noBody b) (tt* , n)) ≡ b
branch-behavior true n = refl
branch-behavior false n = refl

program→zeros : (f : ℕ → Bool) →
  S.node (body (guard f)) ≡ S.node yesBody → f ≡ all-false
program→zeros f p i n =
  (sym (notnot (f n)) ∙ cong not (sym (branch-behavior (not (f n)) n)
                                ∙ cong (λ z → at-env z n) p)) i

zeros→program : (f : ℕ → Bool) →
  f ≡ all-false → S.node (body (guard f)) ≡ S.node yesBody
zeros→program f p = cong (λ h → S.node (body h)) (zeros→guard f p)
                   ∙ S.edge (S.β-true yesBody noBody)

Connected : S.Raw → S.Raw → Type₁
Connected a b = ∥ S.node a ≡ S.node b ∥₁

-- This lower bound concerns the mere existence of a conversion, even if
-- all evidence of the chosen clock path is discarded. It also applies to
-- decision procedures for just the subfamily of branches exhibited here.
component-test→WLPO : ((a : S.Raw) → Dec (Connected a yesBody)) → SequenceWLPO
component-test→WLPO test f = decide-via
  (PT.rec (isSet→ isSetBool f all-false) (program→zeros f))
  (λ p → ∣ zeros→program f p ∣₁) (test (body (guard f)))

-- In particular, a normalization function defined on the HIT preserves
-- every presented conversion automatically. Adding reflection and a
-- discrete target supplies the hypothetical component test.
decidable-normal-forms→WLPO : ∀ {u} {D : Type u}
  (readback : S.Form → D) (discrete : (x y : D) → Dec (x ≡ y)) →
  ((a : S.Raw) → readback (S.node a) ≡ readback (S.node yesBody) → Connected a yesBody) →
  SequenceWLPO
decidable-normal-forms→WLPO {D = D} readback discrete reflect =
  component-test→WLPO (λ a → by-normal-form a (discrete _ _))
  where
  by-normal-form : (a : S.Raw) → Dec (readback (S.node a) ≡ readback (S.node yesBody)) →
                   Dec (Connected a yesBody)
  by-normal-form a (yes p) = yes (reflect a p)
  by-normal-form a (no m) = no (PT.rec (λ ()) (λ p → m (cong readback p)))
