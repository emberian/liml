{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantSubstitutionCore where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Functions.FunExtEquiv using (funExtDep)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeSingleWarrants
import GenerativeVariableWarrants
import GenerativeSubBinderWarrants
import GenerativeStructuralArity
import GenerativeStructuralAt
import GenerativeStructuralTracks

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers using (module B; module D; WEnv; atLine; evalW; extendW)
  module B = W.B using (EnvLine; sub-family; under-sub)
  module D = W.D using (Env; eval; extend; subEnv; substitution)
  module V = GenerativeStructuralArity.Model K T Answers using (sval; sval-agrees; sval⁺)
  module Payment = GenerativeVariableWarrants.Model K T Answers using (WeakenW; sub-paid)
  open GenerativeSubBinderWarrants.Model K T Answers using (under-sub-paid)
  module Bound = GenerativeStructuralAt.Model K T Answers using (module Sub)
  module Tracks = GenerativeStructuralTracks.Model K T Answers using (module Sub)
  open GenerativeSingleWarrants.Model K T Answers using (retag-warrant)

  module At {Γ Δ a b} (σ : L.Sub Γ Δ) (F : S.Ty (Γ L.▻ a) b) (x : L.Term Γ a)
    (δ : D.Env Δ) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where
    open Tracks.Sub σ δ γ q
    open Bound.Sub σ F x δ⁺ γ⁺ q track (V.sval σ x δ γ q) (V.sval⁺ σ x δ⁺ γ⁺ q track)
      public using (open-w; close-w)

  module Conditional (weakenW : Payment.WeakenW) where
    -- Each substituted variable brings its own receipt. Applications,
    -- projections and pairs follow the moving argument through the codomain.
    subC : ∀ {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a} {t : L.Term Γ a}
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (d : S.Has s A t)
      (δ : D.Env Δ) (η : W.WEnv u δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
      (q : B.EnvLine (D.subEnv σ δ) γ) (paid : Payment.sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q) →
      PathP (λ i → B.sub-family σ A δ γ q (V.sval σ t δ γ q i) i)
        (W.evalW (Z.substituteHas fit d) δ η) (W.evalW d γ ξ)
    subC σ fit (S.var v) δ η γ ξ q paid = paid v
    subC {s = s} {u} σ fit (S.lam {A = A} {B = F} {t = b} form body) δ η γ ξ q paid i x =
      funExtDep {A = λ j → B.sub-family σ A δ γ q x j} {B = λ j _ → B.sub-family (L.liftS σ) F
        (D.extend δ x) (D.extend γ x) (B.under-sub σ δ γ q x)
        (V.sval (L.liftS σ) b (D.extend δ x) (D.extend γ x) (B.under-sub σ δ γ q x) j) j}
        (λ {h₀} {h₁} hx → subC (L.liftS σ) (Z.liftSub fit) body
          (D.extend δ x) (W.extendW {s = u} {S.subTy σ A} η h₀)
          (D.extend γ x) (W.extendW {s = s} {A} ξ h₁)
          (B.under-sub σ δ γ q x)
          (under-sub-paid weakenW σ fit η ξ q paid {A = A} x hx)) i
    subC σ fit (S.app {B = F} {f = f} {x} form df dx) δ η γ ξ q paid =
      retag-warrant (sym (C.sub-at σ F x)) acted δ η ◁
        At.close-w σ F x δ γ q (λ i → V.sval σ (L.app f x) δ γ q i)
          (λ i → subC σ fit df δ η γ ξ q paid i (V.sval σ x δ γ q i) (subC σ fit dx δ η γ ξ q paid i))
      where
      acted = S.app (Z.substituteForm (Z.liftSub fit) form) (Z.substituteHas fit df) (Z.substituteHas fit dx)
    subC σ fit (S.pair {B = F} {x} {y} form dx dy) δ η γ ξ q paid i =
      subC σ fit dx δ η γ ξ q paid i , field-path i
      where
      F′ = S.subTy (L.liftS σ) F
      x′ = L.substT σ x
      y′ = L.substT σ y
      field-path = cong (transport (W.atLine F′ x′ δ (D.eval y′ δ)))
        (retag-warrant (C.sub-at σ F x) (Z.substituteHas fit dy) δ η)
        ◁ At.open-w σ F x δ γ q (λ i → V.sval σ y δ γ q i) (λ i → subC σ fit dy δ η γ ξ q paid i)
    subC σ fit (S.first form p) δ η γ ξ q paid i = fst (subC σ fit p δ η γ ξ q paid i)
    subC σ fit (S.second {B = F} {p} formA formF dp) δ η γ ξ q paid =
      retag-warrant (sym (C.sub-at σ F (L.firstT p))) acted δ η ◁
        At.close-w σ F (L.firstT p) δ γ q (λ i → V.sval σ (L.secondT p) δ γ q i)
          (λ i → snd (subC σ fit dp δ η γ ξ q paid i))
      where
      acted = S.second (Z.substituteForm fit formA) (Z.substituteForm (Z.liftSub fit) formF) (Z.substituteHas fit dp)
    subC σ fit (S.conv {t = t} e form d) δ η γ ξ q paid i =
      transport (λ j → Tracks.Sub.conv-square σ δ γ q e (V.sval σ t δ γ q i) i j)
        (subC σ fit d δ η γ ξ q paid i)

    -- This is the same erased path used by the denotational interpretation
    -- of a written substitution followed by an arbitrary supplied clock route.
    substW : ∀ {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a} {t : L.Term Γ a}
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (d : S.Has s A t)
      (δ : D.Env Δ) (η : W.WEnv u δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
      (q : B.EnvLine (D.subEnv σ δ) γ) (paid : Payment.sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q) →
      PathP (λ i → B.sub-family σ A δ γ q
        ((D.substitution σ t δ ∙ cong (D.eval t) (λ j v → q v j)) i) i)
        (W.evalW (Z.substituteHas fit d) δ η) (W.evalW d γ ξ)
    substW {A = A} {t} σ fit d δ η γ ξ q paid =
      subst (λ p → PathP (λ i → B.sub-family σ A δ γ q (p i) i)
        (W.evalW (Z.substituteHas fit d) δ η) (W.evalW d γ ξ))
        (V.sval-agrees σ t δ γ q) (subC σ fit d δ η γ ξ q paid)
