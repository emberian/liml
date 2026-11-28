{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantRelation where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeEmbedding
import GenerativeFamilyChart
import PureLambdaDenotation
import PureLambdaFullCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeFamilyChart.Model K T Answers using (tagged; Graph; graphSet; conv)
  open GenerativeEmbedding.Model K T Answers using (El; convert-family)
  open PureLambdaDenotation.Model K T using (Env; Val)
  open PureLambdaFullCoherence.Model K T using (context)

  module At {Γ a} (ρ : Env Γ) (v : Val a) where
    private variable
      A B F : S.Ty Γ a

    Rel : (e : A S.≅ B) → El A ρ v → El B ρ v → Type ℓ
    Rel e w z = PathP (λ i → convert-family e ρ v i) w z

    -- The outer space identifies the route taken by a generated family.
    -- The displayed value remains in the actual proof-relevant fiber.
    private
      Tag = Graph (Γ , ρ) a
      Total = Σ Tag λ f → fst f v

      edge : (e : A S.≅ B) → tagged A (context ρ) ≡ tagged B (context ρ)
      edge e i = (λ y → convert-family e ρ y i) , conv e (context ρ) i

      pack : (e : A S.≅ B) {w : El A ρ v} {z : El B ρ v} → Rel e w z →
        Path Total (tagged A (context ρ) , w) (tagged B (context ρ) , z)
      pack e h i = edge e i , h i

      unpack : (e : A S.≅ B) {w : El A ρ v} {z : El B ρ v} →
        Path Total (tagged A (context ρ) , w) (tagged B (context ρ) , z) → Rel e w z
      unpack e {w} {z} h = subst (λ p → PathP (λ i → fst (p i) v) w z)
        (graphSet (Γ , ρ) a _ _ (cong fst h) (edge e)) (λ i → snd (h i))

    align : (e f : A S.≅ B) {w : El A ρ v} {z : El B ρ v} → Rel e w z → Rel f w z
    align e f h = unpack f (pack e h)

    left : (e : A S.≅ B) (f : B S.≅ F) {w : El A ρ v} {z : El F ρ v} →
      Rel (C.eq-trans e f) w z → Rel f (transport (convert-family e ρ v) w) z
    left e f {w} h = unpack f
      (sym (pack e (transport-filler (convert-family e ρ v) w)) ∙ pack (C.eq-trans e f) h)

    right : (f : A S.≅ F) (e : B S.≅ F) {w : El A ρ v} {z : El B ρ v} →
      Rel (C.eq-trans f (C.eq-sym e)) w z → Rel f w (transport (convert-family e ρ v) z)
    right f e {z = z} h = unpack f
      (pack (C.eq-trans f (C.eq-sym e)) h ∙ pack e (transport-filler (convert-family e ρ v) z))

    chain : (e : A S.≅ B) (f : B S.≅ F) {x : El A ρ v} {y : El B ρ v} {z : El F ρ v} →
      Rel e x y → Rel f y z → Rel (C.eq-trans e f) x z
    chain e f p q = unpack (C.eq-trans e f) (pack e p ∙ pack f q)

    between : ∀ {A₀ B₀ : S.Ty Γ a} (d : A₀ S.≅ A) (e : A S.≅ B) (f : B₀ S.≅ B)
      {v₀ : El A₀ ρ v} {x : El A ρ v} {w₀ : El B₀ ρ v} {y : El B ρ v} →
      Rel d v₀ x → Rel (C.eq-trans d (C.eq-trans e (C.eq-sym f))) v₀ w₀ → Rel f w₀ y → Rel e x y
    between d e f p q r = unpack e
      (sym (pack d p) ∙∙ pack (C.eq-trans d (C.eq-trans e (C.eq-sym f))) q ∙∙ pack f r)
