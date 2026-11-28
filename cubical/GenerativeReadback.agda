{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReadback where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaNormal as L
import PureLambdaDirected as P
open import GenerativeTelescope
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as S

private
  variable
    Γ : L.Ctx
    a b : L.Ty
    T : Tel Γ
    A : Ty Γ a
    B : Ty (Γ L.▻ a) b

  pi-domain : Form T (pi A B) → Form T A
  pi-domain (piF F G) = F

  pi-body : Form T (pi A B) → Form (snoc T A) B
  pi-body (piF F G) = G

  sigma-domain : Form T (sigma A B) → Form T A
  sigma-domain (sigmaF F G) = F

  sigma-body : Form T (sigma A B) → Form (snoc T A) B
  sigma-body (sigmaF F G) = G

  -- A conversion above the lambda may change the key indexing its formal
  -- argument. Check the actual argument at the original domain before
  -- substituting it, then convert the resulting codomain at that argument.
  apply-body : ∀ {body x} → Valid T → Has T (pi A B) (L.lam body) →
    Has T A x → Has T (atTy B x) (L.substT (L.single x) body)
  apply-body V (lam F d) k = S.singleHas k d
  apply-body {x = x} V (conv (eq-pi e b) formed h) k =
    conv (C.sub-eq (L.single x) b) (S.singleForm k (pi-body formed))
      (apply-body V h (conv (C.eq-sym e) (pi-domain (S.formation V h)) k))

  take-first : ∀ {x y} → Valid T → Has T (sigma A B) (L.pairT x y) → Has T A x
  take-first V (pair F h k) = h
  take-first V (conv (eq-sigma e d) F h) = conv e (sigma-domain F) (take-first V h)

  take-second : ∀ {x y} → Valid T → Has T (sigma A B) (L.pairT x y) →
    Has T (atTy B (L.firstT (L.pairT x y))) y
  take-second {B = B} {x = x} {y} V h@(pair F k l) =
    conv (C.at-cong (L.eq-sym (L.eq-beta-first x y)) B) (S.singleForm (first (S.formation V k) h) F) l
  take-second V h@(conv (eq-sigma e d) F k) =
    conv (C.sub-eq (L.single _) d)
      (S.singleForm (first (sigma-domain F) h) (sigma-body F)) (take-second V k)

  function-eta : ∀ {A : Ty Γ (a L.⇒ b)} {f} → Valid T → Has T A f →
    Has T A (L.lam (L.app (L.rename L.wk f) (L.var L.vz)))
  function-eta {A = pi A B} V d = lam F (subst (λ Q → Has _ Q _) (C.eta-at B) called)
    where
    F = pi-domain (S.formation V d)
    moved = S.weaken {A = A} d
    called = app (pi-body (S.formation (snocV V F) moved)) moved (var L.vz)

  pair-eta : ∀ {A : Ty Γ (a L.⊗ b)} {p} → Valid T → Has T A p →
    Has T A (L.pairT (L.firstT p) (L.secondT p))
  pair-eta {A = sigma A B} V d =
    pair (sigma-body form) (first (sigma-domain form) d) (second (sigma-domain form) (sigma-body form) d)
    where form = S.formation V d

-- Applications, dependent pairs and second projections all have a type
-- containing a source term. Reduction of that term must move the type
-- index as well. Only conversions of dependent TYPES occur in these rules.
preserves : ∀ {t u : L.Term Γ a} {T : Tel Γ} {A : Ty Γ a} →
  Valid T → P.Step t u → Has T A t → Has T A u
preserves V P.stay h = h
preserves V (P.chain e d) h = preserves V d (preserves V e h)
preserves V e (conv c F h) = conv c F (preserves V e h)
preserves V (P.lamS e) (lam F h) = lam F (preserves (snocV V F) e h)
preserves V (P.appS e d) orig@(app {B = B} F h k) =
  conv (C.at-cong (L.eq-sym (P.equation d)) B) (S.formation V orig)
    (app F (preserves V e h) (preserves V d k))
preserves V (P.pairS e d) (pair {B = B} F h k) =
  pair F moved (conv (C.at-cong (P.equation e) B) (S.singleForm moved F) (preserves V d k))
  where moved = preserves V e h
preserves V (P.firstS e) (first F h) = first F (preserves V e h)
preserves V (P.secondS e) orig@(second {B = B} F G h) =
  conv (C.at-cong (L.eq-sym (L.eq-first (P.equation e))) B) (S.formation V orig)
    (second F G (preserves V e h))
preserves V (P.betaS body x) (app F h k) = apply-body V h k
preserves V (P.fstBetaS x y) (first F h) = take-first V h
preserves V (P.sndBetaS x y) (second F G h) = take-second V h
preserves V (P.etaS f) h = function-eta V h
preserves V (P.pairEtaS p) h = pair-eta V h

-- Produce a source derivation for the exact finite tree emitted by the
-- existing arity normalizer, at the source program's original family.
readback : ∀ {t : L.Term Γ a} {T : Tel Γ} {A : Ty Γ a} →
  Valid T → Has T A t → Has T A (L.embed (L.nf t))
readback {t = t} V h = preserves V (P.normalize t) h
