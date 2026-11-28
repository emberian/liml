{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRenBinder where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeTelescopeActions as C
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeAtCoherence
import GenerativeStructuralAt
import GenerativeSingleWarrants
import GenerativeWarrantRoutes
import GenerativeVariableWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module F = GenerativeFamilyChart.Model K T Answers
  module At = GenerativeAtCoherence.Model K T Answers
  module Bound = GenerativeStructuralAt.Model K T Answers
  open GenerativeSingleWarrants.Model K T Answers using (retag-warrant)
  module B = F.B
  module D = F.D
  module G = F.G
  module H = F.H

  private
    variable
      Γ Δ : L.Ctx
      a b : L.Ty
      w : H.C.World

  module Payment = GenerativeVariableWarrants.Model K T Answers
  open Payment public using (ren-paid; sub-paid; WeakenW; weak-paid)

  module Routes = GenerativeWarrantRoutes.Model K T Answers
  open Routes public using (Receipt; read-route; edge; val-tag; val-edge; ren-edge; sub-edge; retag-edge; enter-edge)

  private
    -- The first leg changes the written family at a fixed input. The
    -- second carries the input along its supplied path.
    prepend : ∀ {ℓ₁ ℓ₂ ℓ₃} {X : Type ℓ₁} {Y : Type ℓ₂} (P : X → Y → Type ℓ₃)
      {a b c : X} (p : a ≡ b) (r : b ≡ c) {x y : Y} (q : x ≡ y)
      {u : P a x} {v : P b x} {z : P c y} →
      PathP (λ i → P (p i) x) u v → PathP (λ i → P (r i) (q i)) v z →
      PathP (λ i → P ((p ∙ r) i) (q i)) u z
    prepend P p r q h k i = comp (λ j → P (compPath-filler p r j i) (q (i ∧ j)))
      (λ j → λ { (i = i0) → h i0 ; (i = i1) → k j }) (h i)

  module RenBinder {w : H.C.World} {Γ Δ a} {s : S.Tel Γ} {u : S.Tel Δ} {A : S.Ty Γ a}
    (r : L.Ren Γ Δ) (fit : Z.RenFit s u r) {δ : D.Env Δ} (η : W.WEnv u δ)
    {γ : D.Env Γ} (ξ : W.WEnv s γ) (d : G.Env⁺ w δ) (g : G.Env⁺ w γ)
    (q : B.EnvLine (D.renEnv r δ) γ) (hq : F.Track (λ v → d (r v)) g q)
    (paid : ren-paid {s = s} {u} r fit {δ} η {γ} ξ q) (x : D.Val a) (xp : G.P w a x)
    {h₀ : B.El (S.renTy r A) δ x} {h₁ : B.El A γ x}
    (hx : PathP (λ i → B.ren-family r A δ γ q x i) h₀ h₁) where
    private
      d′ : G.Env⁺ w (D.extend δ x)
      d′ = G.extend⁺ {a = a} {x = x} d xp
      g′ : G.Env⁺ w (D.extend γ x)
      g′ = G.extend⁺ {a = a} {x = x} g xp
      η′ : W.WEnv (S.snoc u (S.renTy r A)) (D.extend δ x)
      η′ = W.extendW {s = u} {A = S.renTy r A} {x = x} η h₀
      ξ′ : W.WEnv (S.snoc s A) (D.extend γ x)
      ξ′ = W.extendW {s = s} {A = A} {x = x} ξ h₁
      fit′ : Z.RenFit (S.snoc s A) (S.snoc u (S.renTy r A)) (L.liftR r)
      fit′ = Z.liftRen {T = s} {U = u} {r = r} {A = A} fit
      q′ : B.EnvLine (D.renEnv (L.liftR r) (D.extend δ x)) (D.extend γ x)
      q′ = B.under-ren r δ γ q x
      hq′ : F.Track (λ v → d′ (L.liftR r v)) g′ q′
      hq′ L.vz = refl
      hq′ (L.vs v) = hq v

    lift-ren-paid : ren-paid {s = S.snoc s A} {S.snoc u (S.renTy r A)} (L.liftR r) fit′ {D.extend δ x} η′ {D.extend γ x} ξ′ q′
    lift-ren-paid L.vz = _◁_ {A = λ i → B.ren-family (L.liftR r) (S.wkTy A)
      (D.extend δ x) (D.extend γ x) q′ x i}
      (retag-warrant {s = S.snoc u (S.renTy r A)} (fit′ L.vz) (S.var L.vz) (D.extend δ x) η′)
      (New.open-w (λ _ → x) (λ i → hx i))
      where
      module New = Bound.Boundary {w} {a} (ren-edge r A d g q hq)
        (sym (At.wk-edge (S.renTy r A) d x xp))
        (λ i → F.tagged (fit′ L.vz i) d′) (sym (At.wk-edge A g x xp))
        (ren-edge (L.liftR r) (S.wkTy A) d′ g′ q′ hq′)
    lift-ren-paid {b} (L.vs v) = _◁_ {A = λ i → B.ren-family (L.liftR r) (S.wkTy V)
      (D.extend δ x) (D.extend γ x) q′ (q v i) i}
      (retag-warrant {s = S.snoc u (S.renTy r A)} (fit′ (L.vs v)) (S.var (L.vs (r v))) (D.extend δ x) η′)
      (Old.open-w (λ i → q v i) (λ i → joined i))
      where
      V : S.Ty Γ b
      V = S.lookup s v
      F₀ : F.tagged (S.lookup u (r v)) d ≡ F.tagged (S.renTy r V) d
      F₀ i = F.tagged (fit v i) d
      F₁ : F.tagged (S.renTy r V) d ≡ F.tagged V g
      F₁ = ren-edge r V d g q hq
      retyped : PathP (λ i → B.El (fit v i) δ (δ (r v))) (η (r v))
        (W.evalW {s = u} {A = S.renTy r V} {t = L.var (r v)} (Z.retag {T = u} (fit v) (S.var (r v))) δ η)
      retyped i = W.evalW (subst-filler (λ C → S.Has u C (L.var (r v))) (fit v) (S.var (r v)) i) δ η
      joined : PathP (λ i → fst ((F₀ ∙ F₁) i) (q v i)) (η (r v)) (ξ v)
      joined = prepend (λ (f : F.Graph w b) (z : D.Val b) → fst f z) F₀ F₁ (q v) retyped (paid v)
      module Old = Bound.Boundary {w} {b} (F₀ ∙ F₁)
        (sym (At.wk-edge (S.lookup u (r v)) d x xp))
        (λ i → F.tagged (fit′ (L.vs v) i) d′) (sym (At.wk-edge V g x xp))
        (ren-edge (L.liftR r) (S.wkTy V) d′ g′ q′ hq′)
  open RenBinder public using (lift-ren-paid)

  -- Give the new binder its own name and move the remaining variable
  -- certificates along the supplied environment. Callers can then descend
  -- under a binder at every semantic value, including a fresh function.
  under-ren-paid : ∀ {s : S.Tel Γ} {u : S.Tel Δ} (r : L.Ren Γ Δ) (fit : Z.RenFit s u r)
    {δ : D.Env Δ} (η : W.WEnv u δ) {γ : D.Env Γ} (ξ : W.WEnv s γ)
    (q : B.EnvLine (D.renEnv r δ) γ) → ren-paid {s = s} {u} r fit {δ} η {γ} ξ q →
    {A : S.Ty Γ a} (x : D.Val a) {h₀ : B.El (S.renTy r A) δ x} {h₁ : B.El A γ x} →
    PathP (λ i → B.ren-family r A δ γ q x i) h₀ h₁ →
    ren-paid {s = S.snoc s A} {S.snoc u (S.renTy r A)} (L.liftR r) (Z.liftRen {T = s} {U = u} {A = A} fit)
      {D.extend δ x} (W.extendW η h₀) {D.extend γ x} (W.extendW ξ h₁) (B.under-ren r δ γ q x)
  under-ren-paid {Δ = Δ} {a = a} {s = s} {u} r fit {δ} η {γ} ξ q paid {A} x {h₀} {h₁} hx =
    lift-ren-paid {w = w′} {s = s} {u} {A = A} r fit {δ} η {γ} ξ d g q hq paid x xp {h₀} {h₁} hx
    where
    w′ : H.C.World
    w′ = (Δ L.▻ a) , D.extend δ x
    d : G.Env⁺ w′ δ
    d n = H.context (D.extend δ x) (L.vs n)
    xp : G.P w′ a x
    xp = H.context (D.extend δ x) (L.vz {A = a})
    g : G.Env⁺ w′ γ
    g {b} v = subst (G.P w′ b) (q v) (d (r v))
    hq : F.Track (λ v → d (r v)) g q
    hq {b} v = subst-filler (G.P w′ b) (q v) (d (r v))

