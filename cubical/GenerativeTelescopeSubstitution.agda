{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeTelescope
import GenerativeTelescopeActions as C

private
  variable
    Γ Δ Ξ : L.Ctx
    a b : L.Ty
    T U Z : Tel Γ
    A B : Ty Γ a

retag : ∀ {T : Tel Γ} {A B : Ty Γ a} {t} → A ≡ B → Has T A t → Has T B t
retag {T = T} {t = t} p = subst (λ C → Has T C t) p

-- Renamings preserve the written types of the variables they select.
RenFit : Tel Γ → Tel Δ → L.Ren Γ Δ → Type
RenFit {Γ} T U r = ∀ {a} (v : L.Var Γ a) → lookup U (r v) ≡ renTy r (lookup T v)

liftRen : ∀ {T : Tel Γ} {U : Tel Δ} {r : L.Ren Γ Δ} {A : Ty Γ a} → RenFit T U r →
  RenFit (snoc T A) (snoc U (renTy r A)) (L.liftR r)
liftRen {r = r} {A} h L.vz = sym (C.ren-wk r A)
liftRen {T = T} {r = r} h (L.vs v) = cong wkTy (h v) ∙ sym (C.ren-wk r (lookup T v))

mutual
  renameForm : ∀ {T : Tel Γ} {U : Tel Δ} {r : L.Ren Γ Δ} {A : Ty Γ a} →
    RenFit T U r → Form T A → Form U (renTy r A)
  renameForm h nameF = nameF
  renameForm h (replyF k) = replyF (renameHas h k)
  renameForm h (piF A B) = piF (renameForm h A) (renameForm (liftRen h) B)
  renameForm h (sigmaF A B) = sigmaF (renameForm h A) (renameForm (liftRen h) B)

  renameHas : ∀ {T : Tel Γ} {U : Tel Δ} {r : L.Ren Γ Δ} {A : Ty Γ a} {t} →
    RenFit T U r → Has T A t → Has U (renTy r A) (L.rename r t)
  renameHas {r = r} h (var v) = retag (h v) (var (r v))
  renameHas h (lam A t) = lam (renameForm h A) (renameHas (liftRen h) t)
  renameHas {r = r} h (app {B = B} {x = x} F f t) =
    retag (sym (C.ren-at r B x)) (app (renameForm (liftRen h) F) (renameHas h f) (renameHas h t))
  renameHas {r = r} h (pair {B = B} {x = x} F t u) =
    pair (renameForm (liftRen h) F) (renameHas h t) (retag (C.ren-at r B x) (renameHas h u))
  renameHas h (first F p) = first (renameForm h F) (renameHas h p)
  renameHas {r = r} h (second {B = B} {p = p} A F q) =
    retag (sym (C.ren-at r B (L.firstT p))) (second (renameForm h A) (renameForm (liftRen h) F) (renameHas h q))
  renameHas {r = r} h (conv e B t) = conv (C.ren-eq r e) (renameForm h B) (renameHas h t)

weakening : ∀ {T : Tel Γ} {A : Ty Γ a} → RenFit T (snoc T A) L.wk
weakening _ = refl

weaken : ∀ {T : Tel Γ} {A : Ty Γ a} {B : Ty Γ b} {t} →
  Has T B t → Has (snoc T A) (wkTy B) (L.rename L.wk t)
weaken {T = T} {A} = renameHas (weakening {T = T} {A})

weakenForm : ∀ {T : Tel Γ} {A : Ty Γ a} {B : Ty Γ b} → Form T B → Form (snoc T A) (wkTy B)
weakenForm {T = T} {A} = renameForm (weakening {T = T} {A})

-- A map's entry is an actual authored term at the reindexed variable
-- type. An equality of the two interpreted worlds supplies no such entry.
SubFit : Tel Γ → Tel Δ → L.Sub Γ Δ → Type
SubFit {Γ} T U θ = ∀ {a} (v : L.Var Γ a) → Has U (subTy θ (lookup T v)) (θ v)

liftSub : ∀ {T : Tel Γ} {U : Tel Δ} {θ : L.Sub Γ Δ} {A : Ty Γ a} → SubFit T U θ →
  SubFit (snoc T A) (snoc U (subTy θ A)) (L.liftS θ)
liftSub {θ = θ} {A} h L.vz = retag (sym (C.sub-wk θ A)) (var L.vz)
liftSub {T = T} {θ = θ} h (L.vs v) = retag (sym (C.sub-wk θ (lookup T v))) (weaken (h v))

mutual
  substituteForm : ∀ {T : Tel Γ} {U : Tel Δ} {θ : L.Sub Γ Δ} {A : Ty Γ a} →
    SubFit T U θ → Form T A → Form U (subTy θ A)
  substituteForm h nameF = nameF
  substituteForm h (replyF k) = replyF (substituteHas h k)
  substituteForm h (piF A B) = piF (substituteForm h A) (substituteForm (liftSub h) B)
  substituteForm h (sigmaF A B) = sigmaF (substituteForm h A) (substituteForm (liftSub h) B)

  substituteHas : ∀ {T : Tel Γ} {U : Tel Δ} {θ : L.Sub Γ Δ} {A : Ty Γ a} {t} →
    SubFit T U θ → Has T A t → Has U (subTy θ A) (L.substT θ t)
  substituteHas h (var v) = h v
  substituteHas h (lam A t) = lam (substituteForm h A) (substituteHas (liftSub h) t)
  substituteHas {θ = θ} h (app {B = B} {x = x} F f t) =
    retag (sym (C.sub-at θ B x)) (app (substituteForm (liftSub h) F) (substituteHas h f) (substituteHas h t))
  substituteHas {θ = θ} h (pair {B = B} {x = x} F t u) =
    pair (substituteForm (liftSub h) F) (substituteHas h t) (retag (C.sub-at θ B x) (substituteHas h u))
  substituteHas h (first A p) = first (substituteForm h A) (substituteHas h p)
  substituteHas {θ = θ} h (second {B = B} {p = p} A F q) =
    retag (sym (C.sub-at θ B (L.firstT p)))
      (second (substituteForm h A) (substituteForm (liftSub h) F) (substituteHas h q))
  substituteHas {θ = θ} h (conv e B t) = conv (C.sub-eq θ e) (substituteForm h B) (substituteHas h t)

identity : ∀ {T : Tel Γ} → SubFit T T L.idS
identity {T = T} v = retag (sym (C.sub-id (lookup T v))) (var v)

compose : ∀ {T : Tel Γ} {U : Tel Δ} {Z : Tel Ξ} {σ : L.Sub Γ Δ} {τ : L.Sub Δ Ξ} →
  SubFit T U σ → SubFit U Z τ → SubFit T Z (λ v → L.substT τ (σ v))
compose {T = T} {σ = σ} {τ} f g v = retag (C.sub-comp σ τ (lookup T v)) (substituteHas g (f v))

singleMap : ∀ {T : Tel Γ} {A : Ty Γ a} {x} → Has T A x → SubFit (snoc T A) T (L.single x)
singleMap {A = A} {x} t L.vz = retag (sym (C.at-wk A x)) t
singleMap {T = T} {x = x} t (L.vs v) = retag (sym (C.at-wk (lookup T v) x)) (var v)

singleHas : ∀ {T : Tel Γ} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {x t} →
  Has T A x → Has (snoc T A) B t → Has T (atTy B x) (L.substT (L.single x) t)
singleHas x = substituteHas (singleMap x)

singleForm : ∀ {T : Tel Γ} {A : Ty Γ a} {B : Ty (Γ L.▻ a) b} {x} →
  Has T A x → Form (snoc T A) B → Form T (atTy B x)
singleForm x = substituteForm (singleMap x)

lookupForm : ∀ {T : Tel Γ} → Valid T → (v : L.Var Γ a) → Form T (lookup T v)
lookupForm (snocV p A) L.vz = weakenForm A
lookupForm (snocV p A) (L.vs v) = weakenForm (lookupForm p v)

formation : ∀ {T : Tel Γ} {A : Ty Γ a} {t} → Valid T → Has T A t → Form T A
formation V (var v) = lookupForm V v
formation V (lam A t) = piF A (formation (snocV V A) t)
formation V (app F f x) = singleForm x F
formation V (pair B x y) = sigmaF (formation V x) B
formation V (first A p) = A
formation V (second A B p) = singleForm (first A p) B
formation V (conv e B t) = B
