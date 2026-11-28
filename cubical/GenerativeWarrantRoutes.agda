{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantRoutes where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeAtCoherence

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

  -- A receipt retains its warrant as well as its tagged family and value.
  -- Composite paths can be read over a specified generated route because
  -- the space of tagged points is a set, even when the warrant has loops.
  Receipt : H.C.World → L.Ty → Type (ℓ-suc ℓ)
  Receipt w a = Σ (F.Point w a) (F.Warrant {w} {a})

  abstract
    read-route : ∀ {w a} {f g : F.Graph w a} {y z : H.Graph w a}
      (p : f ≡ g) (q : y ≡ z) {h : fst f (fst y)} {k : fst g (fst z)} →
      Path (Receipt w a) ((f , y) , h) ((g , z) , k) →
      PathP (λ i → fst (p i) (fst (q i))) h k
    read-route {w} {a} p q {h} {k} e = subst
      (λ r → PathP (λ i → F.Warrant {w} {a} (r i)) h k)
      (F.pointSet w a _ _ (cong fst e) (λ i → p i , q i)) (cong snd e)

  edge : ∀ {w a} {f g : F.Graph w a} {y z : H.Graph w a} (p : f ≡ g) (q : y ≡ z)
    {h : fst f (fst y)} {k : fst g (fst z)} →
    PathP (λ i → fst (p i) (fst (q i))) h k →
    Path (Receipt w a) ((f , y) , h) ((g , z) , k)
  edge p q h i = (p i , q i) , h i

  val-tag : ∀ {w a} {x : D.Val a} → G.P w a x → H.Graph w a
  val-tag {a = a} {x = x} h = x , H.reify a h

  val-edge : ∀ {w a} {x y : D.Val a} {m : G.P w a x} {n : G.P w a y} (p : x ≡ y) →
    PathP (λ i → G.P w a (p i)) m n → val-tag {w = w} {a = a} m ≡ val-tag n
  val-edge {a = a} p h i = p i , H.reify a (h i)

  ren-edge : (r : L.Ren Γ Δ) (A : S.Ty Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (d : G.Env⁺ w δ) (g : G.Env⁺ w γ) (q : B.EnvLine (D.renEnv r δ) γ)
    (h : F.Track (λ v → d (r v)) g q) → F.tagged (S.renTy r A) d ≡ F.tagged A g
  ren-edge r A {δ} {γ} d g q h i = (λ z → B.ren-family r A δ γ q z i) , F.ren r A d g q h i

  sub-edge : (σ : L.Sub Γ Δ) (A : S.Ty Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (d : G.Env⁺ w δ) (g : G.Env⁺ w γ) (q : B.EnvLine (D.subEnv σ δ) γ)
    (h : F.Track (λ v → G.eval⁺ (σ v) d) g q) → F.tagged (S.subTy σ A) d ≡ F.tagged A g
  sub-edge σ A {δ} {γ} d g q h i = (λ z → B.sub-family σ A δ γ q z i) , F.sub σ A d g q h i

  abstract
    retag-edge : ∀ {s : S.Tel Γ} {A C : S.Ty Γ a} {t : L.Term Γ a}
      (p : A ≡ C) (e : S.Has s A t) {ρ : D.Env Γ} (d : G.Env⁺ w ρ) (η : W.WEnv s ρ) →
      Path (Receipt w a)
        ((F.tagged A d , val-tag {w = w} {a = a} (G.eval⁺ t d)) , W.evalW e ρ η)
        ((F.tagged C d , val-tag {w = w} {a = a} (G.eval⁺ t d)) , W.evalW (Z.retag p e) ρ η)
    retag-edge {a = a} {s = s} {t = t} p e {ρ} d η i =
      (F.tagged (p i) d , val-tag {a = a} (G.eval⁺ t d)) ,
      W.evalW (subst-filler (λ C → S.Has s C t) p e i) ρ η

  abstract
    enter-edge : (C : S.Ty Γ b) {ρ : D.Env Γ} (g : G.Env⁺ w ρ)
      (x : D.Val a) (xp : G.P w a x) (z : D.Val b) (zp : G.P w b z) (k : B.El C ρ z) →
      Path (Receipt w b)
        ((F.tagged C g , val-tag {w = w} {a = b} zp) , k)
        ((F.tagged (S.wkTy {b = a} C) (G.extend⁺ {x = x} g xp) , val-tag {w = w} {a = b} zp) ,
         transport (sym (W.wkLine C ρ x z)) k)
    enter-edge {b = b} C {ρ} g x xp z zp k i =
      (At.wk-edge C g x xp (~ i) , val-tag {a = b} zp) , transport-filler (sym (W.wkLine C ρ x z)) k i

