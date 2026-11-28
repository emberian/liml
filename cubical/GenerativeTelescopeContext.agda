{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeContext where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeTelescope
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as W

private
  variable
    Γ : L.Ctx
    a : L.Ty

-- Two presentations can convert declaration by declaration. This is a
-- relation over a written spine, so a step must still name its predecessor.
infix 4 _≋_
data _≋_ : ∀ {Γ} → Tel Γ → Tel Γ → Type where
  same-root : root ≋ root
  same-snoc : ∀ {Γ a} {T U : Tel Γ} {A B : Ty Γ a} →
    T ≋ U → A ≅ B → snoc T A ≋ snoc U B

ctx-refl : (T : Tel Γ) → T ≋ T
ctx-refl root = same-root
ctx-refl (snoc T A) = same-snoc (ctx-refl T) (C.eq-refl A)

ctx-sym : {T U : Tel Γ} → T ≋ U → U ≋ T
ctx-sym same-root = same-root
ctx-sym (same-snoc p q) = same-snoc (ctx-sym p) (C.eq-sym q)

ctx-trans : {T U Z : Tel Γ} → T ≋ U → U ≋ Z → T ≋ Z
ctx-trans same-root same-root = same-root
ctx-trans (same-snoc p q) (same-snoc r s) = same-snoc (ctx-trans p r) (C.eq-trans q s)

private
  -- A re-declaration acts on variable typings. Turning that action into
  -- one simultaneous substitution also accounts for occurrences in keys.
  Slots : Tel Γ → Tel Γ → Type
  Slots {Γ} T U = ∀ {a} (v : L.Var Γ a) → Has U (lookup T v) (L.var v)

  entries : ∀ {T U : Tel Γ} → Slots T U → W.SubFit T U L.idS
  entries {T = T} f v = W.retag (sym (C.sub-id (lookup T v))) (f v)

  move-form : ∀ {T U : Tel Γ} {A : Ty Γ a} → Slots T U → Form T A → Form U A
  move-form {T = T} {U} {A} f d =
    subst (Form U) (C.sub-id A) (W.substituteForm (entries {T = T} f) d)

  variables : ∀ {T U : Tel Γ} → Valid T → T ≋ U → Slots T U
  variables rootV same-root ()
  variables (snocV V F) (same-snoc p q) L.vz =
    conv (C.ren-eq L.wk (C.eq-sym q)) (W.weakenForm (move-form (variables V p) F)) (var L.vz)
  variables (snocV V F) (same-snoc p q) (L.vs v) = W.weaken (variables V p v)

redeclare : ∀ {T U : Tel Γ} → Valid T → T ≋ U → W.SubFit T U L.idS
redeclare {T = T} V p = entries {T = T} (variables V p)

retelescopeForm : ∀ {T U : Tel Γ} {A : Ty Γ a} → Valid T → T ≋ U → Form T A → Form U A
retelescopeForm V p = move-form (variables V p)

retelescopeHas : ∀ {T U : Tel Γ} {A : Ty Γ a} {t} → Valid T → T ≋ U → Has T A t → Has U A t
retelescopeHas {U = U} {A} {t} V p d =
  subst (Has U A) (S.subst-id t) (W.retag (C.sub-id A) (W.substituteHas (redeclare V p) d))
