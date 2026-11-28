{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantRenaming where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeSingleWarrants
import GenerativeRenBinder
import GenerativeStructuralArity
import GenerativeStructuralTracks
import GenerativeStructuralAt

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; evalW; WEnv; extendW; wkLine; atLine)
  module D = B.D
  open GenerativeRenBinder.Model K T Answers using (WeakenW; ren-paid; under-ren-paid; weak-paid)
  open GenerativeStructuralArity.Model K T Answers using (rval; rval⁺; rval-agrees)
  open GenerativeStructuralTracks.Model K T Answers using () renaming (module Ren to Track)
  open GenerativeStructuralAt.Model K T Answers using () renaming (module Ren to OpenAt)
  open GenerativeSingleWarrants.Model K T Answers using (retag-warrant)

  private
    variable
      Γ Δ : L.Ctx
      a : L.Ty

  module At {Γ Δ a b} (r : L.Ren Γ Δ) (F : S.Ty (Γ L.▻ a) b) (x : L.Term Γ a)
    (δ : D.Env Δ) (γ : D.Env Γ) (q : B.EnvLine (D.renEnv r δ) γ) where
    open Track r δ γ q
    open OpenAt r F x δ⁺ γ⁺ q track (rval r x δ γ q) (rval⁺ r x δ⁺ γ⁺ q track)
      public using (open-w; close-w)

  -- Give the receiving program the warrants for the variables it actually
  -- selects. Every source term then has an evidence path along those slots,
  -- even when its result is a function consuming another higher warrant.
  renC : ∀ {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (r : L.Ren Γ Δ) (fit : Z.RenFit s u r) (d : S.Has s A t)
    (δ : D.Env Δ) (η : WEnv u δ) (γ : D.Env Γ) (ξ : WEnv s γ)
    (q : B.EnvLine (D.renEnv r δ) γ) (paid : ren-paid {s = s} {u} r fit {δ} η {γ} ξ q) →
    PathP (λ i → B.ren-family r A δ γ q (rval r t δ γ q i) i)
      (evalW (Z.renameHas {T = s} {U = u} fit d) δ η) (evalW d γ ξ)
  renC {s = s} {u} r fit (S.var v) δ η γ ξ q paid = paid v
  renC {s = s} {u} r fit (S.lam {A = A} {B = F} {t = body} d h) δ η γ ξ q paid i x =
    funExtNonDep {A = λ j → B.ren-family r A δ γ q x j}
      {B = λ j → B.ren-family (L.liftR r) F (D.extend δ x) (D.extend γ x) (B.under-ren r δ γ q x)
        (rval r (L.lam body) δ γ q j x) j}
      {f = λ p → evalW (Z.renameHas {T = S.snoc s A} {U = S.snoc u (S.renTy r A)} (Z.liftRen {T = s} {U = u} {A = A} fit) h)
        (D.extend δ x) (extendW {s = u} {S.renTy r A} {δ} {x} η p)}
      {g = λ p′ → evalW h (D.extend γ x) (extendW {s = s} {A} {γ} {x} ξ p′)}
      (λ {p} {p′} e → renC {s = S.snoc s A} {S.snoc u (S.renTy r A)} {F} {body}
        (L.liftR r) (Z.liftRen {T = s} {U = u} {A = A} fit) h (D.extend δ x)
        (extendW {s = u} {S.renTy r A} {δ} {x} η p) (D.extend γ x) (extendW {s = s} {A} {γ} {x} ξ p′)
        (B.under-ren r δ γ q x) (under-ren-paid {s = s} {u} r fit {δ} η {γ} ξ q paid {A} x {p} {p′} e)) i
  renC {s = s} {u} r fit (S.app {B = F} {f = f} {x} d h k) δ η γ ξ q paid =
    retag-warrant (sym (C.ren-at r F x)) raw δ η ◁ At.close-w r F x δ γ q (λ i → rval r (L.app f x) δ γ q i)
      (λ i → renC {s = s} {u} r fit h δ η γ ξ q paid i (rval r x δ γ q i) (renC {s = s} {u} r fit k δ η γ ξ q paid i))
    where
    raw = S.app (Z.renameForm (Z.liftRen fit) d) (Z.renameHas {T = s} {U = u} fit h) (Z.renameHas {T = s} {U = u} fit k)
  renC {s = s} {u} r fit (S.pair {B = F} {x} {y} d h k) δ η γ ξ q paid i = renC {s = s} {u} r fit h δ η γ ξ q paid i , tail i
    where
    p = retag-warrant (C.ren-at r F x) (Z.renameHas {T = s} {U = u} fit k) δ η
    tail = cong (transport (atLine (S.renTy (L.liftR r) F) (L.rename r x) δ (D.eval (L.rename r y) δ))) p
      ◁ At.open-w r F x δ γ q (λ j → rval r y δ γ q j) (λ j → renC {s = s} {u} r fit k δ η γ ξ q paid j)
  renC {s = s} {u} r fit (S.first d h) δ η γ ξ q paid i = fst (renC {s = s} {u} r fit h δ η γ ξ q paid i)
  renC {s = s} {u} r fit (S.second {B = F} {p} d e h) δ η γ ξ q paid =
    retag-warrant (sym (C.ren-at r F z)) raw δ η ◁ At.close-w r F z δ γ q (λ i → snd (rval r p δ γ q i))
      (λ i → snd (renC {s = s} {u} r fit h δ η γ ξ q paid i))
    where
    z = L.firstT p
    raw = S.second (Z.renameForm {T = s} {U = u} fit d) (Z.renameForm (Z.liftRen fit) e) (Z.renameHas {T = s} {U = u} fit h)
  renC {s = s} {u} r fit (S.conv {t = t} e d h) δ η γ ξ q paid i =
    transport (λ j → Track.conv-square r δ γ q e (rval r t δ γ q i) i j)
      (renC {s = s} {u} r fit h δ η γ ξ q paid i)

  renameW : ∀ {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (r : L.Ren Γ Δ) (fit : Z.RenFit s u r) (d : S.Has s A t)
    (δ : D.Env Δ) (η : WEnv u δ) (γ : D.Env Γ) (ξ : WEnv s γ)
    (q : B.EnvLine (D.renEnv r δ) γ) (paid : ren-paid {s = s} {u} r fit {δ} η {γ} ξ q) →
    PathP (λ i → B.ren-family r A δ γ q ((D.rename-eval r t δ ∙ cong (D.eval t) (λ j v → q v j)) i) i)
      (evalW (Z.renameHas {T = s} {U = u} fit d) δ η) (evalW d γ ξ)
  renameW {s = s} {u} {A = A} {t} r fit d δ η γ ξ q paid =
    subst (λ e → PathP (λ i → B.ren-family r A δ γ q (e i) i) (evalW (Z.renameHas {T = s} {U = u} fit d) δ η) (evalW d γ ξ))
      (rval-agrees r t δ γ q) (renC {s = s} {u} r fit d δ η γ ξ q paid)

  weakenW : WeakenW
  weakenW {u = u} {A} {C} {t} d δ η x h =
    subst (λ e → PathP (λ i → wkLine C δ x (e i) i)
      (evalW (Z.weaken {A = A} d) (D.extend δ x) (extendW η h)) (evalW d δ η))
      (sym (rUnit (D.rename-eval L.wk t (D.extend δ x))))
      (renameW L.wk (Z.weakening {T = u} {A}) d (D.extend δ x) (extendW η h) δ η
        (λ _ → refl) (weak-paid {u = u} {A} δ η x h))
