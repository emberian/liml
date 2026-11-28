{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalInversion where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Empty.Base using (⊥)
import PureLambdaSyntax as L
import PureLambdaStructure as St
open import GenerativeTelescope
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as S

private variable
  Γ : L.Ctx
  a b : L.Ty
  T : Tel Γ
  A : Ty Γ a
  B : Ty (Γ L.▻ a) b

dom : Ty Γ (a L.⇒ b) → Ty Γ a
dom (pi A B) = A
cod : Ty Γ (a L.⇒ b) → Ty (Γ L.▻ a) b
cod (pi A B) = B
left : Ty Γ (a L.⊗ b) → Ty Γ a
left (sigma A B) = A
right : Ty Γ (a L.⊗ b) → Ty (Γ L.▻ a) b
right (sigma A B) = B

dom-cong : {U V : Ty Γ (a L.⇒ b)} → U ≅ V → dom U ≅ dom V
dom-cong (eq-pi e _) = e
cod-cong : {U V : Ty Γ (a L.⇒ b)} → U ≅ V → cod U ≅ cod V
cod-cong (eq-pi _ e) = e
left-cong : {U V : Ty Γ (a L.⊗ b)} → U ≅ V → left U ≅ left V
left-cong (eq-sigma e _) = e
right-cong : {U V : Ty Γ (a L.⊗ b)} → U ≅ V → right U ≅ right V
right-cong (eq-sigma _ e) = e

-- A neutral key can consult its own arguments; its result type is
-- determined by the head variable and the successive eliminations.
synth : (T : Tel Γ) → L.Ne Γ a → Ty Γ a
synth T (L.head v) = lookup T v
synth T (n L.· x) = atTy (cod (synth T n)) (L.embed x)
synth T (L.firstN n) = left (synth T n)
synth T (L.secondN n) = atTy (right (synth T n)) (L.firstT (L.embedNe n))

principal : (n : L.Ne Γ a) {A : Ty Γ a} → Has T A (L.embedNe n) → synth T n ≅ A
principal (L.head v) (var .v) = C.eq-refl _
principal (f L.· x) (app _ h _) = C.sub-eq (L.single (L.embed x)) (cod-cong (principal f h))
principal (L.firstN n) (first _ h) = left-cong (principal n h)
principal (L.secondN n) (second _ _ h) = C.sub-eq (L.single (L.firstT (L.embedNe n))) (right-cong (principal n h))

principal n (conv e _ h) = C.eq-trans (principal n h) e

function-form : {F : Ty Γ (a L.⇒ b)} → Form T F → Form T (dom F)
function-form (piF A _) = A

-- Convert the binder by a witnessed identity substitution. This lets a
-- checker inspect a lambda through arbitrary type conversions above it.
rebind : ∀ {U V : Ty Γ a} {B : Ty (Γ L.▻ a) b} {t} →
  Form T U → U ≅ V → Has (snoc T U) B t → Has (snoc T V) B t
rebind {T = T} {U = U} {V} {B} {t} formed e h =
  subst (Has (snoc T V) B) (St.subst-id t)
    (S.retag (C.sub-id B) (S.substituteHas fit h))
  where
  fit : S.SubFit (snoc T U) (snoc T V) L.idS
  fit L.vz = S.retag (sym (C.sub-id (wkTy U))) (conv (C.ren-eq L.wk (C.eq-sym e))
    (S.weakenForm formed) (var L.vz))
  fit (L.vs v) = S.retag (sym (C.sub-id (wkTy (lookup T v)))) (var (L.vs v))

body-at : ∀ {t} → Valid T → Has T (pi A B) (L.lam t) → Has (snoc T A) B t
body-at V (lam _ h) = h
body-at V (conv (eq-pi e d) (piF F G) h) =
  conv d G (rebind (function-form (S.formation V h)) e (body-at V h))

first-at : ∀ {x y} → Has T (sigma A B) (L.pairT x y) → Has T A x
first-at (pair _ h _) = h
first-at (conv (eq-sigma e _) (sigmaF F G) h) = conv e F (first-at h)

second-at : ∀ {x y} → Has T (sigma A B) (L.pairT x y) → Has T (atTy B x) y
second-at (pair _ _ h) = h
second-at {x = x} (conv (eq-sigma e d) (sigmaF F G) h) =
  conv (C.sub-eq (L.single x) d) (S.singleForm (conv e F (first-at h)) G) (second-at h)

private variable
  f : L.Term Γ (a L.⇒ b)
  x : L.Term Γ a
  p : L.Term Γ (a L.⊗ b)

deny-call : (∀ {U V} → Has T (pi U V) f → Has T U x → ⊥) → Has T A (L.app f x) → ⊥
deny-call reject (app _ h k) = reject h k
deny-call reject (conv _ _ h) = deny-call reject h

deny-first : (∀ {U V} → Has T (sigma U V) p → ⊥) → Has T A (L.firstT p) → ⊥
deny-first reject (first _ h) = reject h
deny-first reject (conv _ _ h) = deny-first reject h

deny-second : (∀ {U V} → Has T (sigma U V) p → ⊥) → Has T A (L.secondT p) → ⊥
deny-second reject (second _ _ h) = reject h
deny-second reject (conv _ _ h) = deny-second reject h

eliminate : ∀ {f x} (P : Ty Γ (a L.⇒ b)) → Valid T →
  Has T P f → Has T (dom P) x → Has T (atTy (cod P) x) (L.app f x)
eliminate (pi A B) V f x with S.formation V f
... | piF _ F = app F f x

project-left : ∀ {p} (Q : Ty Γ (a L.⊗ b)) → Valid T →
  Has T Q p → Has T (left Q) (L.firstT p)
project-left (sigma A B) V p with S.formation V p
... | sigmaF F _ = first F p

project-right : ∀ {p} (Q : Ty Γ (a L.⊗ b)) → Valid T →
  Has T Q p → Has T (atTy (right Q) (L.firstT p)) (L.secondT p)
project-right (sigma A B) V p with S.formation V p
... | sigmaF F G = second F G p
