{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRenamingCriterion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import PureLambdaDenotation
open import PureLambdaDiscrete using (varIndex; varIndex-inj)
open import GenerativeRenamingReflection using (Injective; reflect-term)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- A separating model can expose one bit at every arity. Functions store
-- that bit in a constant result; their observer applies a fixed argument.
-- This model tests syntax only. Resident key and ticket spaces remain free.
private
  module B = PureLambdaDenotation.Model Bool Bool

  bit : (a : L.Ty) → Bool → B.Val a
  bit L.key x = x
  bit L.ticket x = x
  bit (a L.⊗ b) x = bit a x , bit b x
  bit (a L.⇒ b) x = λ _ → bit b x

  observe : (a : L.Ty) → B.Val a → Bool
  observe L.key x = x
  observe L.ticket x = x
  observe (a L.⊗ b) x = observe a (fst x)
  observe (a L.⇒ b) f = observe b (f (bit a false))

  returns : (a : L.Ty) (x : Bool) → observe a (bit a x) ≡ x
  returns L.key _ = refl
  returns L.ticket _ = refl
  returns (a L.⊗ b) x = returns a x
  returns (a L.⇒ b) x = returns b x

  marks : ℕ → ℕ → Bool
  marks i j with discreteℕ i j
  ... | yes _ = true
  ... | no _ = false

  same : (i : ℕ) → marks i i ≡ true
  same i with discreteℕ i i
  ... | yes _ = refl
  ... | no bad = rec (bad refl)

  other : (i j : ℕ) → (i ≡ j → ⊥) → marks i j ≡ false
  other i j bad with discreteℕ i j
  ... | yes equal = rec (bad equal)
  ... | no _ = refl

  mark : ℕ → B.Env Γ
  mark i {a} v = bit a (marks i (varIndex v))

separate : (v w : L.Var Γ a) → (v ≡ w → ⊥) → L.var v L.≈ L.var w → ⊥
separate {a = a} v w different e = true≢false
  (sym (same i) ∙ sym (returns a (marks i i)) ∙ cong (observe a) (B.sound e (mark i)) ∙
   returns a (marks i j) ∙ other i j (λ p → different (varIndex-inj p)))
  where
  i = varIndex v
  j = varIndex w

var-injective : (v w : L.Var Γ a) → L.var v L.≈ L.var w → v ≡ w
var-injective v w e with discreteℕ (varIndex v) (varIndex w)
... | yes p = varIndex-inj p
... | no collision = rec (separate v w (λ p → collision (cong varIndex p)) e)

Reflects : L.Ren Γ Δ → Type
Reflects {Γ = Γ} r = ∀ {a} (s t : L.Term Γ a) → L.rename r s L.≈ L.rename r t → s L.≈ t

criterion : (r : L.Ren Γ Δ) → (Injective r → Reflects r) × (Reflects r → Injective r)
criterion r .fst h s t = reflect-term r h {s} {t}
criterion r .snd h v w p = var-injective v w (h (L.var v) (L.var w) (S.eq-path (cong L.var p)))

-- A fresh key-valued reader separates variables of any arity. The
-- separating environment picks the Boolean observer as that reader.
query : (v : L.Var Γ a) → L.Term (Γ L.▻ (a L.⇒ L.key)) L.key
query v = L.app (L.var L.vz) (L.var (L.vs v))

reader-injective : (v w : L.Var Γ a) → query v L.≈ query w → v ≡ w
reader-injective {a = a} v w e with discreteℕ (varIndex v) (varIndex w)
... | yes equal = varIndex-inj equal
... | no distinct = rec (true≢false
  (sym (same i) ∙ sym (returns a (marks i i)) ∙
   B.sound e (B.extend (mark i) (observe a)) ∙ returns a (marks i j) ∙ other i j distinct))
  where
  i = varIndex v
  j = varIndex w
