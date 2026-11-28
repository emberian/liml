{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaMixedCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Data.Sigma.Properties using (ΣPathP; PathPΣ)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import PureLambdaFullCoherence

module Model {ℓ} (K T : Type ℓ) where
  module H = PureLambdaFullCoherence.Model K T
  open H.C

  module At (w : World) (a : L.Ty) where
    -- A configuration retains its semantic substitution after the binder is
    -- opened. Its free variables have certificates usable after further opens.
    record Config : Type ℓ where
      constructor at
      field
        scope : L.Ctx
        env : D.Env scope
        evidence : H.G.Env⁺ w env
        body : L.Term scope a

    value : Config → D.Val a
    value (at _ γ _ t) = D.eval t γ

    term : Config → H.Graph w a
    term (at _ γ η t) = D.eval t γ , H.reify a (H.G.eval⁺ t η)

    data Step : Config → Config → Type ℓ where
      equation : ∀ {Γ t u} (γ : D.Env Γ) (η : H.G.Env⁺ w γ) → t L.≈ u →
        Step (at Γ γ η t) (at Γ γ η u)
      rename-step : ∀ {Γ Δ} (r : L.Ren Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ)
        (η : H.G.Env⁺ w δ) → Step (at Δ δ η (L.rename r t))
          (at Γ (D.renEnv r δ) (λ v → η (r v)) t)
      subst-step : ∀ {Γ Δ} (θ : L.Sub Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ)
        (η : H.G.Env⁺ w δ) → Step (at Δ δ η (L.substT θ t))
          (at Γ (D.subEnv θ δ) (λ v → H.G.eval⁺ (θ v) η) t)

    interpret : ∀ {x y} → Step x y → value x ≡ value y
    interpret (equation γ η e) = D.sound e γ
    interpret (rename-step r t δ η) = D.rename-eval r t δ
    interpret (subst-step θ t δ η) = D.substitution θ t δ

    evidence-path : ∀ {x y} (e : Step x y) →
      PathP (λ i → Repr w a (interpret e i)) (snd (term x)) (snd (term y))
    evidence-path (equation γ η e) i = H.reify a (H.G.sound⁺ e η i)
    evidence-path (rename-step r t δ η) i = H.reify a (H.G.ren⁺ r t η i)
    evidence-path (subst-step θ t δ η) i = H.reify a (H.G.sub⁺ θ t η i)

    data Derivation : Config → Config → Type ℓ where
      step : ∀ {x y} → Step x y → Derivation x y
      idD : ∀ {x} → Derivation x x
      invert : ∀ {x y} → Derivation x y → Derivation y x
      chain : ∀ {x y z} → Derivation x y → Derivation y z → Derivation x z

    route : ∀ {x y} → Derivation x y → value x ≡ value y
    route (step e) = interpret e
    route idD = refl
    route (invert e) = sym (route e)
    route (chain e f) = route e ∙ route f

    route⁺ : ∀ {x y} (e : Derivation x y) →
      PathP (λ i → Repr w a (route e i)) (snd (term x)) (snd (term y))
    route⁺ (step e) = evidence-path e
    route⁺ idD = refl
    route⁺ (invert e) i = route⁺ e (~ i)
    route⁺ (chain e f) = compPathP' {B = Repr w a} (route⁺ e) (route⁺ f)

    coherent : ∀ {x y} (e f : Derivation x y) → route e ≡ route f
    coherent {x} {y} e f = cong (cong fst)
      (H.graphSet w a (term x) (term y) (ΣPathP (route e , route⁺ e)) (ΣPathP (route f , route⁺ f)))

    -- Once one route is known, checking an arbitrary external route against
    -- exactly those two chart certificates is a 2-path problem. This is an
    -- equivalence of types and retains the higher paths of the clock.
    classify : ∀ {x y} (e : Derivation x y) (p : value x ≡ value y) →
      (route e ≡ p) ≃ PathP (λ i → Repr w a (p i)) (snd (term x)) (snd (term y))
    classify {x} {y} e = recognizeId over (route⁺ e) total
      where
      over : value x ≡ value y → Type ℓ
      over p = PathP (λ i → Repr w a (p i)) (snd (term x)) (snd (term y))
      total : isContr (Σ (value x ≡ value y) over)
      fst total = route e , route⁺ e
      snd total z = cong PathPΣ
        (H.graphSet w a (term x) (term y) (ΣPathP (route e , route⁺ e)) (ΣPathP z))

    square : ∀ {x y x′ y′} (e : Derivation x y) (f : Derivation x′ y′)
      (l : Derivation x x′) (r : Derivation y y′) → Square (route e) (route f) (route l) (route r)
    square e f l r i j = fst (sq i j)
      where
      lift-route : ∀ {s t} → Derivation s t → term s ≡ term t
      lift-route p = ΣPathP (route p , route⁺ p)
      sq = isSet→SquareP (λ _ _ → H.graphSet w a)
        (lift-route e) (lift-route f) (lift-route l) (lift-route r)

  -- Substitute through authored conversion, or open the substitution first
  -- and run the original conversion at the environment it actually produced.
  substitute-square : ∀ {Γ Δ a} (θ : L.Sub Γ Δ) {t u : L.Term Γ a} (e : t L.≈ u) (δ : D.Env Δ) →
    Square (D.sound (S.subst-eq θ e) δ) (D.sound e (D.subEnv θ δ))
      (D.substitution θ t δ) (D.substitution θ u δ)
  substitute-square {Δ = Δ} {a} θ {t} {u} e δ = A.square
    (A.step (A.equation δ η (S.subst-eq θ e)))
    (A.step (A.equation _ (λ v → H.G.eval⁺ (θ v) η) e))
    (A.step (A.subst-step θ t δ η)) (A.step (A.subst-step θ u δ η))
    where
    module A = At (Δ , δ) a
    η = H.context δ

  rename-square : ∀ {Γ Δ a} (r : L.Ren Γ Δ) {t u : L.Term Γ a} (e : t L.≈ u) (δ : D.Env Δ) →
    Square (D.sound (S.rename-eq r e) δ) (D.sound e (D.renEnv r δ))
      (D.rename-eval r t δ) (D.rename-eval r u δ)
  rename-square {Δ = Δ} {a} r {t} {u} e δ = A.square
    (A.step (A.equation δ η (S.rename-eq r e)))
    (A.step (A.equation _ (λ v → η (r v)) e))
    (A.step (A.rename-step r t δ η)) (A.step (A.rename-step r u δ η))
    where
    module A = At (Δ , δ) a
    η = H.context δ

