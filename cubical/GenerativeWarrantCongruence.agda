{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantCongruence where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeAtCoherence
import GenerativeWarrantInterpretation
open import GenerativeWarrantSquares

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers

  -- Specializing a family at a converting argument gives the four
  -- faces needed to compare computations using that argument.
  open GenerativeAtCoherence.Model K T Answers using (at-square)

  carry-app : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b}
    {f f′ x x′} {e : f L.≈ f′} {d : x L.≈ x′}
    (formed : G.Form (G.snoc s A) F) (result : G.Form s (G.atTy F x))
    {h : G.Has s (G.pi A F) f} {h′ : G.Has s (G.pi A F) f′}
    {k : G.Has s A x} {k′ : G.Has s A x′} →
    Carries e h h′ → Carries d k k′ →
    Carries (L.eq-app e d) (G.app formed h k)
      (G.conv (C.at-cong (L.eq-sym d) F) result (G.app formed h′ k′))
  carry-app {F = F} {e = e} {d} formed result fh kh ρ η =
    close-return (λ z i j → at-square F (L.eq-sym d) ρ (D.sound (L.eq-app e d) ρ z) i j)
      (λ z → fh ρ η z (D.sound d ρ z) (kh ρ η z))

  carry-pair : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b}
    {x x′ y y′} {e : x L.≈ x′} {d : y L.≈ y′}
    (formed : G.Form (G.snoc s A) F) (result : G.Form s (G.atTy F x′))
    {h : G.Has s A x} {h′ : G.Has s A x′}
    {k : G.Has s (G.atTy F x) y} {k′ : G.Has s (G.atTy F x) y′} →
    Carries e h h′ → Carries d k k′ →
    Carries (L.eq-pair e d) (G.pair formed h k)
      (G.pair formed h′ (G.conv (C.at-cong e F) result k′))
  carry-pair {F = F} {e = e} {d} formed result fh kh ρ η i =
    fh ρ η i , open-field (λ z i j → at-square F e ρ (D.sound d ρ z) i j) (λ z → kh ρ η z) i

  carry-second : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b}
    {p p′} {e : p L.≈ p′}
    (domain : G.Form s A) (formed : G.Form (G.snoc s A) F) (result : G.Form s (G.atTy F (L.firstT p)))
    {h : G.Has s (G.sigma A F) p} {h′ : G.Has s (G.sigma A F) p′} →
    Carries e h h′ →
    Carries (L.eq-second e) (G.second domain formed h)
      (G.conv (C.at-cong (L.eq-sym (L.eq-first e)) F) result (G.second domain formed h′))
  carry-second {F = F} {e = e} domain formed result fh ρ η =
    close-return (λ z i j → at-square F (L.eq-sym (L.eq-first e)) ρ (snd (D.sound e ρ z)) i j)
      (λ z → snd (fh ρ η z))
