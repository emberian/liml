{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeContext where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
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

-- A changed declaration converts only the lookup at the same position.
-- Its later binders weaken that conversion; neither lookup nor its key
-- acquires a new term when a telescope is presented differently.
lookup-back : ∀ {T U : Tel Γ} → T ≋ U → (v : L.Var Γ a) → lookup U v ≅ lookup T v
lookup-back (same-snoc p q) L.vz = C.ren-eq L.wk (C.eq-sym q)
lookup-back (same-snoc p q) (L.vs v) = C.ren-eq L.wk (lookup-back p v)

under : ∀ {T U : Tel Γ} {A : Ty Γ a} → T ≋ U → snoc T A ≋ snoc U A
under {A = A} p = same-snoc p (C.eq-refl A)

-- Rebuild the original derivation at the identical term. In particular
-- its binder, argument and projection evidence still computes directly
-- after re-declaration, without round trips through an identity term
-- substitution and paths of compound terms.
mutual
  retelescopeForm : ∀ {T U : Tel Γ} {A : Ty Γ a} → Valid T → T ≋ U → Form T A → Form U A
  retelescopeForm V p nameF = nameF
  retelescopeForm V p (replyF k) = replyF (retelescopeHas V p k)
  retelescopeForm V p (piF A B) = piF (retelescopeForm V p A) (retelescopeForm (snocV V A) (under p) B)
  retelescopeForm V p (sigmaF A B) = sigmaF (retelescopeForm V p A) (retelescopeForm (snocV V A) (under p) B)

  retelescopeHas : ∀ {T U : Tel Γ} {A : Ty Γ a} {t} → Valid T → T ≋ U → Has T A t → Has U A t
  retelescopeHas V p (var v) =
    conv (lookup-back p v) (move-form (variables V p) (W.lookupForm V v)) (var v)
  retelescopeHas V p (lam A t) = lam (retelescopeForm V p A) (retelescopeHas (snocV V A) (under p) t)
  retelescopeHas V p (app B f x) = app (retelescopeForm (snocV V (W.formation V x)) (under p) B)
    (retelescopeHas V p f) (retelescopeHas V p x)
  retelescopeHas V p (pair B x y) = pair (retelescopeForm (snocV V (W.formation V x)) (under p) B)
    (retelescopeHas V p x) (retelescopeHas V p y)
  retelescopeHas V p (first A q) = first (retelescopeForm V p A) (retelescopeHas V p q)
  retelescopeHas V p (second A B q) = second (retelescopeForm V p A)
    (retelescopeForm (snocV V A) (under p) B) (retelescopeHas V p q)
  retelescopeHas V p (conv e F h) = conv e (retelescopeForm V p F) (retelescopeHas V p h)
