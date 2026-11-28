{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubBinderWarrants where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeTelescopeActions as C
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeAtCoherence
import GenerativeStructuralAt
import GenerativeSingleWarrants
import GenerativeVariableWarrants
import GenerativeWarrantRoutes

private
  -- Compose displayed paths in a binary family along both input paths at once.
  join : ∀ {ℓ ℓ′ ℓ″} {X : Type ℓ} {Y : Type ℓ′} (Z : X → Y → Type ℓ″)
    {x y z : X} {a b c : Y} (p : x ≡ y) (q : y ≡ z) (r : a ≡ b) (s : b ≡ c)
    {h : Z x a} {k : Z y b} {l : Z z c} →
    PathP (λ i → Z (p i) (r i)) h k → PathP (λ i → Z (q i) (s i)) k l →
    PathP (λ i → Z ((p ∙ q) i) ((r ∙ s) i)) h l
  join Z p q r s u v i = comp (λ j → Z (compPath-filler p q j i) (compPath-filler r s j i))
    (λ j → λ { (i = i0) → u i0 ; (i = i1) → v j }) (u i)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module F = GenerativeFamilyChart.Model K T Answers
  module At = GenerativeAtCoherence.Model K T Answers
  module B = F.B
  module D = F.D
  module G = F.G
  module H = F.H

  private
    variable
      Γ Δ : L.Ctx
      a b : L.Ty
      w : H.C.World

  open GenerativeVariableWarrants.Model K T Answers using (sub-paid; WeakenW)
  module Bound = GenerativeStructuralAt.Model K T Answers
  open GenerativeSingleWarrants.Model K T Answers using (retag-warrant)
  private
    frame : ∀ {w a} {x y z t : F.Graph w a}
      (left : x ≡ y) (right : z ≡ t) (before : x ≡ z) (after : y ≡ t)
      (u : I → D.Val a) (h : (i : I) → fst (before i) (u i)) →
      PathP (λ i → fst (after i) (u i)) (transport (λ j → fst (left j) (u i0)) (h i0))
        (transport (λ j → fst (right j) (u i1)) (h i1))
    frame {w} {a} left right before after u h i = transport
      (λ j → fst (isSet→SquareP (λ _ _ → F.graphSet w a) left right before after i j) (u i)) (h i)

  module Routes = GenerativeWarrantRoutes.Model K T Answers
  open Routes using (sub-edge)

  module SubBinder {w : H.C.World} {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a}
    (weak : WeakenW) (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) {δ : D.Env Δ} (η : W.WEnv u δ)
    {γ : D.Env Γ} (ξ : W.WEnv s γ) (d : G.Env⁺ w δ) (g : G.Env⁺ w γ)
    (q : B.EnvLine (D.subEnv σ δ) γ) (hq : F.Track (λ v → G.eval⁺ (σ v) d) g q)
    (paid : sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q) (x : D.Val a) (xp : G.P w a x)
    {h₀ : B.El (S.subTy σ A) δ x} {h₁ : B.El A γ x}
    (hx : PathP (λ i → B.sub-family σ A δ γ q x i) h₀ h₁) where
    private
      d′ : G.Env⁺ w (D.extend δ x)
      d′ = G.extend⁺ {a = a} {x = x} d xp
      g′ : G.Env⁺ w (D.extend γ x)
      g′ = G.extend⁺ {a = a} {x = x} g xp
      η′ : W.WEnv (S.snoc u (S.subTy σ A)) (D.extend δ x)
      η′ = W.extendW {s = u} {A = S.subTy σ A} {x = x} η h₀
      ξ′ : W.WEnv (S.snoc s A) (D.extend γ x)
      ξ′ = W.extendW {s = s} {A = A} {x = x} ξ h₁
      fit′ : Z.SubFit (S.snoc s A) (S.snoc u (S.subTy σ A)) (L.liftS σ)
      fit′ = Z.liftSub {T = s} {U = u} {θ = σ} {A = A} fit
      q′ : B.EnvLine (D.subEnv (L.liftS σ) (D.extend δ x)) (D.extend γ x)
      q′ = B.under-sub σ δ γ q x
      hq′ : F.Track (λ v → G.eval⁺ (L.liftS σ v) d′) g′ q′
      hq′ L.vz = refl
      hq′ {b} (L.vs v) = compPathP' {B = G.P w b} (G.ren⁺ L.wk (σ v) d′) (hq v)

    abstract
      newest : PathP (λ i → B.sub-family (L.liftS σ) (S.wkTy A) (D.extend δ x) (D.extend γ x) q′ x i)
        (W.evalW (fit′ L.vz) (D.extend δ x) η′) (ξ′ L.vz)
      newest = retag-warrant {s = S.snoc u (S.subTy σ A)} (sym (C.sub-wk σ A)) (S.var L.vz) (D.extend δ x) η′ ◁
        New.open-w (λ _ → x) (λ i → hx i)
        where
        module New = Bound.Boundary {w} {a} (sub-edge σ A d g q hq) (sym (At.wk-edge (S.subTy σ A) d x xp))
          (λ i → F.tagged (C.sub-wk σ A (~ i)) d′) (sym (At.wk-edge A g x xp))
          (sub-edge (L.liftS σ) (S.wkTy A) d′ g′ q′ hq′)

    -- An older slot first crosses weakening, then its original paid route.
    module Older {b : L.Ty} (v : L.Var Γ b) where
      V : S.Ty Γ b
      V = S.lookup s v
      FV : S.Ty Δ b
      FV = S.subTy σ V
      d₀ : S.Has (S.snoc u (S.subTy σ A)) (S.wkTy FV) (L.rename L.wk (σ v))
      d₀ = Z.weaken {T = u} {A = S.subTy σ A} {B = FV} {t = σ v} (fit v)
      z₀ = D.eval (L.rename L.wk (σ v)) (D.extend δ x)
      z₁ = D.eval (σ v) δ
      z₂ = γ v
      hstart : B.El (S.wkTy FV) (D.extend δ x) z₀
      hstart = W.evalW d₀ (D.extend δ x) η′
      hmid : B.El FV δ z₁
      hmid = W.evalW (fit v) δ η
      hend : B.El V γ z₂
      hend = ξ v
      wval : z₀ ≡ z₁
      wval = D.rename-eval L.wk (σ v) (D.extend δ x)
      qval : z₁ ≡ z₂
      qval = q v

      start mid end : F.Graph w b
      start = F.tagged (S.wkTy FV) d′
      mid = F.tagged FV d
      end = F.tagged V g
      weakF : start ≡ mid
      weakF = At.wk-edge FV d x xp
      paidF : mid ≡ end
      paidF = sub-edge σ V d g q hq

      first-hop : PathP (λ i → fst (weakF i) (wval i)) hstart hmid
      first-hop = weak {u = u} {A = S.subTy σ A} {C = FV} {t = σ v} (fit v) δ η x h₀
      second-hop : PathP (λ i → fst (paidF i) (qval i)) hmid hend
      second-hop = paid v

      abstract
        joined : PathP (λ i → fst ((weakF ∙ paidF) i) ((wval ∙ qval) i)) hstart hend
        joined = join (λ (z : F.Graph w b) (t : D.Val b) → fst z t)
          {x = start} {mid} {end} {z₀} {z₁} {z₂} weakF paidF wval qval {hstart} {hmid} {hend}
          first-hop second-hop

      target₀ target₁ : F.Graph w b
      target₀ = F.tagged (S.subTy (L.liftS σ) (S.wkTy V)) d′
      target₁ = F.tagged (S.wkTy V) g′
      leftF : start ≡ target₀
      leftF i = F.tagged (C.sub-wk σ V (~ i)) d′
      rightF : end ≡ target₁
      rightF = sym (At.wk-edge V g x xp)
      liftedF : target₀ ≡ target₁
      liftedF = sub-edge (L.liftS σ) (S.wkTy V) d′ g′ q′ hq′

      cast-entry : W.evalW (fit′ (L.vs v)) (D.extend δ x) η′ ≡
        transport (λ i → fst (leftF i) z₀) hstart
      cast-entry = retag-warrant {s = S.snoc u (S.subTy σ A)} (sym (C.sub-wk σ V)) d₀ (D.extend δ x) η′

      older : PathP (λ i → B.sub-family (L.liftS σ) (S.wkTy V)
        (D.extend δ x) (D.extend γ x) q′ (q′ (L.vs v) i) i)
        (W.evalW (fit′ (L.vs v)) (D.extend δ x) η′) (ξ′ (L.vs v))
      older = cast-entry ◁ frame {w} {b} {start} {target₀} {end} {target₁}
        leftF rightF (weakF ∙ paidF) liftedF (λ i → (wval ∙ qval) i) (λ i → joined i)

    lift-sub-paid : sub-paid {s = S.snoc s A} {S.snoc u (S.subTy σ A)} (L.liftS σ) fit′ {D.extend δ x} η′ {D.extend γ x} ξ′ q′
    lift-sub-paid L.vz = newest
    lift-sub-paid (L.vs v) = Older.older v
  open SubBinder public using (lift-sub-paid)

  -- Name the receiving context and the new binder together. The same
  -- transported tag for each old slot then suffices at every fresh argument.
  under-sub-paid : ∀ {s : S.Tel Γ} {u : S.Tel Δ} → WeakenW →
    (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    {δ : D.Env Δ} (η : W.WEnv u δ) {γ : D.Env Γ} (ξ : W.WEnv s γ)
    (q : B.EnvLine (D.subEnv σ δ) γ) → sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q →
    {A : S.Ty Γ a} (x : D.Val a) {h₀ : B.El (S.subTy σ A) δ x} {h₁ : B.El A γ x} →
    PathP (λ i → B.sub-family σ A δ γ q x i) h₀ h₁ →
    sub-paid {s = S.snoc s A} {S.snoc u (S.subTy σ A)} (L.liftS σ) (Z.liftSub {T = s} {U = u} {A = A} fit)
      {D.extend δ x} (W.extendW η h₀) {D.extend γ x} (W.extendW ξ h₁) (B.under-sub σ δ γ q x)
  under-sub-paid {Δ = Δ} {a = a} {s = s} {u} weak σ fit {δ} η {γ} ξ q paid {A} x {h₀} {h₁} hx =
    lift-sub-paid {w = w′} {s = s} {u} {A = A} weak σ fit {δ} η {γ} ξ d g q hq paid x xp {h₀} {h₁} hx
    where
    w′ : H.C.World
    w′ = (Δ L.▻ a) , D.extend δ x
    d : G.Env⁺ w′ δ
    d n = H.context (D.extend δ x) (L.vs n)
    xp : G.P w′ a x
    xp = H.context (D.extend δ x) (L.vz {A = a})
    g : G.Env⁺ w′ γ
    g {b} v = subst (G.P w′ b) (q v) (G.eval⁺ (σ v) d)
    hq : F.Track (λ v → G.eval⁺ (σ v) d) g q
    hq {b} v = subst-filler (G.P w′ b) (q v) (G.eval⁺ (σ v) d)
