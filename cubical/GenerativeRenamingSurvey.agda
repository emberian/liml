{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRenamingSurvey where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; znots; discreteℕ)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Agda.Builtin.Equality renaming (_≡_ to _≐_; refl to rfl)
import PureLambdaSyntax as L
open import PureLambdaDiscrete using (varIndex; varIndex-inj; sameIndex)
open import PureLambdaCompare using (module Shape)
import GenerativeTelescope as G
open import GenerativeRenamingReflection using (Injective)
import GenerativeFamilyRenamingCriterion as Criterion

private variable
  Γ Δ : L.Ctx
  a b : L.Ty

private
  -- Search the finite spine; arities need not be supplied by the caller.
  At : (Γ : L.Ctx) → L.Ren Γ Δ → ℕ → Type
  At Γ r i = Σ[ a ∈ L.Ty ] Σ[ v ∈ L.Var Γ a ] (varIndex (r v) ≡ i)

  find : (Γ : L.Ctx) (r : L.Ren Γ Δ) (i : ℕ) → Dec (At Γ r i)
  find L.∅ r i = no (λ { (_ , () , _) })
  find (Γ L.▻ a) r i with discreteℕ (varIndex (r L.vz)) i
  ... | yes x = yes (a , L.vz , x)
  ... | no skip with find Γ (λ v → r (L.vs v)) i
  ...   | yes (b , v , x) = yes (b , L.vs v , x)
  ...   | no none = no λ { (_ , L.vz , x) → skip x ; (b , L.vs v , x) → none (b , v , x) }

  IndexInj : L.Ren Γ Δ → Type
  IndexInj {Γ = Γ} r = ∀ {a b} (v : L.Var Γ a) (w : L.Var Γ b) →
    varIndex (r v) ≡ varIndex (r w) → varIndex v ≡ varIndex w

  extend : (r : L.Ren (Γ L.▻ a) Δ) → IndexInj (λ v → r (L.vs v)) →
    (At Γ (λ v → r (L.vs v)) (varIndex (r L.vz)) → ⊥) → IndexInj r
  extend r h m L.vz L.vz _ = refl
  extend r h m L.vz (L.vs w) e = rec (m (_ , w , sym e))
  extend r h m (L.vs v) L.vz e = rec (m (_ , v , e))
  extend r h m (L.vs v) (L.vs w) e = cong suc (h v w e)

data Survey (r : L.Ren Γ Δ) : Type where
  distinct : IndexInj r → Survey r
  collision : ∀ {a} (v w : L.Var Γ a) → (v ≡ w → ⊥) → r v ≡ r w → Survey r

private
  lost : (r : L.Ren Γ Δ) (v : L.Var Γ a) (w : L.Var Γ b) →
    (varIndex v ≡ varIndex w → ⊥) → varIndex (r v) ≡ varIndex (r w) → Survey r
  lost {Γ = Γ} {a = a} r v w different hit = typed (Shape.ind (cong fst (sameIndex (r v) (r w) hit))) w different hit
    where
    typed : ∀ {b} → a ≐ b → (w : L.Var Γ b) → (varIndex v ≡ varIndex w → ⊥) →
      varIndex (r v) ≡ varIndex (r w) → Survey r
    typed rfl w different hit = collision v w (λ e → different (cong varIndex e)) (varIndex-inj hit)

scan : (Γ : L.Ctx) (r : L.Ren Γ Δ) → Survey r
scan L.∅ r = distinct (λ ())
scan (Γ L.▻ a) r with scan Γ (λ v → r (L.vs v))
... | collision v w different equal = collision (L.vs v) (L.vs w)
  (λ p → different (varIndex-inj (cong predℕ (cong varIndex p)))) equal
... | distinct tail with find Γ (λ v → r (L.vs v)) (varIndex (r L.vz))
...   | yes (_ , w , hit) = lost r L.vz (L.vs w) znots (sym hit)
...   | no fresh = distinct (extend r tail fresh)

decide : (r : L.Ren Γ Δ) → Dec (Injective r)
decide {Γ} r with scan Γ r
... | distinct h = yes (λ v w p → varIndex-inj (h v w (cong varIndex p)))
... | collision v w neq p = no (λ h → neq (h v w p))

module Families (T : G.Tel Γ) (V : G.Valid T) (U : G.Tel Δ) (r : L.Ren Γ Δ)
  (fit : ∀ {a} (v : L.Var Γ a) → G.renTy r (G.lookup T v) G.≅ G.lookup U (r v)) where
  module P = Criterion.Paid T V U r fit
  data Result : Type where
    preserves-distinctions : Criterion.FormedReflection T r → Result
    merges : P.NewEquation → Result

  -- A receiver can obtain the concrete, formed counterexample without
  -- supplying the colliding names, a reverse environment, or any inhabitants.
  inspect : Result
  inspect with scan _ r
  ... | distinct h = preserves-distinctions (fst P.formed-criterion (λ v w p → varIndex-inj (h v w (cong varIndex p))))
  ... | collision v w neq p = merges (P.exhibit v w neq p)
