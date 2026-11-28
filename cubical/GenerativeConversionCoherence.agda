{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeConversionCoherence where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import GenerativeFamilyChart
import GenerativeTelescope as G
import GenerativeTelescopeActions as S
import GenerativeEmbedding
import PureLambdaMixedCoherence
import PureLambdaSyntax as L
import PureLambdaStructure as Ls

module Model {ℓ} (K T : Type ℓ) (Answer : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answer
  module D = B.D
  module H = PureLambdaMixedCoherence.Model K T

  module F = GenerativeFamilyChart.Model K T Answer

  -- Different derivations can convert keys at many dependent leaves of a
  -- single type. The resulting equivalences agree throughout that type,
  -- including at arbitrary semantic arguments to its functions.
  agrees : ∀ {Γ a} {A C : G.Ty Γ a} (p q : A G.≅ C) (γ : D.Env Γ) (x : D.Val a) →
    B.convert-family p γ x ≡ B.convert-family q γ x
  agrees G.eq-name G.eq-name γ x = refl
  agrees (G.eq-reply p) (G.eq-reply q) γ x i j = Answer (H.H.all-derivations p q γ i j) x
  agrees (G.eq-pi p q) (G.eq-pi r s) γ f i j =
    (x : D.Val _) → agrees p r γ x i j → agrees q s (D.extend γ x) (f x) i j
  agrees (G.eq-sigma p q) (G.eq-sigma r s) γ x i j =
    Σ (agrees p r γ (fst x) i j) (λ _ → agrees q s (D.extend γ (fst x)) (snd x) i j)

  unit : ∀ {Γ a} (A : G.Ty Γ a) (γ : D.Env Γ) (x : D.Val a) →
    B.convert-family (S.eq-refl A) γ x ≡ refl
  unit G.name γ x = refl
  unit (G.reply k) γ x = refl
  unit (G.pi A C) γ f i j =
    (x : D.Val _) → unit A γ x i j → unit C (D.extend γ x) (f x) i j
  unit (G.sigma A C) γ x i j =
    Σ (unit A γ (fst x) i j) (λ _ → unit C (D.extend γ (fst x)) (snd x) i j)

  loop : ∀ {Γ a} {A : G.Ty Γ a} (p : A G.≅ A) (γ : D.Env Γ) (x : D.Val a) →
    B.convert-family p γ x ≡ refl
  loop {A = A} p γ x = agrees p (S.eq-refl A) γ x ∙ unit A γ x

  -- A whole-family conversion commutes with a written substitution AND
  -- with the user's supplied environment track. In a dependent codomain,
  -- the lifted track also includes the denotation of de Bruijn weakening.
  sub-square : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) {A C : G.Ty Γ a} (p : A G.≅ C)
    (δ : D.Env Δ) (γ : D.Env Γ) (h : B.EnvLine (D.subEnv σ δ) γ) (x : D.Val a) →
    Square (B.convert-family (S.sub-eq σ p) δ x) (B.convert-family p γ x)
      (B.sub-family σ A δ γ h x) (B.sub-family σ C δ γ h x)
  sub-square {Γ} {Δ} {a} σ {A} {C} p δ γ h x i j = fst (square i j) x
    where
    w : F.H.C.World
    w = Δ , δ

    η : F.G.Env⁺ w δ
    η = F.H.context δ

    ξ : F.G.Env⁺ w γ
    ξ {b} v = subst (F.G.P w b) (h v) (F.G.eval⁺ (σ v) η)

    lifted : F.Track (λ v → F.G.eval⁺ (σ v) η) ξ h
    lifted {b} v = subst-filler (F.G.P w b) (h v) (F.G.eval⁺ (σ v) η)

    sub-edge : (Y : G.Ty Γ a) → Path (F.Graph w a) (F.tagged (G.subTy σ Y) η) (F.tagged Y ξ)
    sub-edge Y i = (λ y → B.sub-family σ Y δ γ h y i) , F.sub σ Y η ξ h lifted i

    square = isSet→SquareP (λ _ _ → F.graphSet w a)
      (λ i → (λ y → B.convert-family (S.sub-eq σ p) δ y i) , F.conv (S.sub-eq σ p) η i)
      (λ i → (λ y → B.convert-family p γ y i) , F.conv p ξ i)
      (sub-edge A) (sub-edge C)

  -- Comparison takes place in Entry, which includes every witness and
  -- the actual legacy formation derivation supplied to its consumer.
  same-retyping : ∀ {Γ a} {U : G.Tel Γ} {A C : G.Ty Γ a} {t : L.Term Γ a}
    (p q : A G.≅ C) (ok : G.Form U C) (d : G.Has U A t) (ν : B.Variables U) →
    B.term ν (G.conv p ok d) ≡ B.term ν (G.conv q ok d)
  same-retyping {U = U} {t = t} p q ok d ν i =
    B.retype (B.worlds U) t (λ j γ x → agrees p q (B.I.env (B.worlds U) γ) x i j) (B.term ν d)

  retyping-loop : ∀ {Γ a} {U : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a}
    (p : A G.≅ A) (ok : G.Form U A) (d : G.Has U A t) (ν : B.Variables U) →
    B.term ν (G.conv p ok d) ≡ B.term ν d
  retyping-loop {U = U} {t = t} p ok d ν =
    (λ i → B.retype (B.worlds U) t
      (λ j γ x → loop p (B.I.env (B.worlds U) γ) x i j) (B.term ν d))
    ∙ substRefl {B = λ C → B.Entry (B.worlds U) C t} (B.term ν d)
