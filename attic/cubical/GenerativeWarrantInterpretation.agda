{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantInterpretation where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = B.D

  -- Embedding an authored judgment produces an actual element of the
  -- family at its key. A directed program rewrite must connect those
  -- elements over the very path taken by its erased terms.
  Carries : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t u : L.Term Γ a} →
    t L.≈ u → G.Has s A t → G.Has s A u → Type ℓ
  Carries {Γ} {s = s} {A} e h k = (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    PathP (λ i → B.El A ρ (D.sound e ρ i)) (W.evalW h ρ η) (W.evalW k ρ η)

  carry-chain : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {x y z}
    {e : x L.≈ y} {d : y L.≈ z} {h : G.Has s A x} {k : G.Has s A y} {l : G.Has s A z} →
    Carries e h k → Carries d k l → Carries (L.eq-trans e d) h l
  carry-chain {A = A} {e = e} {d} fh kh ρ η =
    compPathP' {B = B.El A ρ} {p = D.sound e ρ} {q = D.sound d ρ} (fh ρ η) (kh ρ η)

  carry-conv : ∀ {Γ a} {s : G.Tel Γ} {A A′ : G.Ty Γ a} {x y}
    {e : x L.≈ y} (c : A G.≅ A′) (F : G.Form s A′) {h : G.Has s A x} {k : G.Has s A y} →
    Carries e h k → Carries e (G.conv c F h) (G.conv c F k)
  carry-conv {e = e} c F h ρ η i = transport (B.convert-family c ρ (D.sound e ρ i)) (h ρ η i)

  carry-lam : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {x y}
    {e : x L.≈ y} (formed : G.Form s A) {h : G.Has (G.snoc s A) F x} {k : G.Has (G.snoc s A) F y} →
    Carries e h k → Carries (L.eq-lam e) (G.lam formed h) (G.lam formed k)
  carry-lam formed h ρ η i x hx = h (D.extend ρ x) (W.extendW η hx) i

  carry-first : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {x y}
    {e : x L.≈ y} (formed : G.Form s A) {h : G.Has s (G.sigma A F) x} {k : G.Has s (G.sigma A F) y} →
    Carries e h k → Carries (L.eq-first e) (G.first formed h) (G.first formed k)
  carry-first formed h ρ η i = fst (h ρ η i)
