{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCutPath where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as S
import GenerativeTelescopeContext as C
import GenerativeEmbedding

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module I = B.I
  module D = B.D

  -- Interpreting a declaration conversion changes the entire cut,
  -- including the dependent receipts carried by its worlds and the
  -- environment those worlds expose to resident programs.
  cut-path : ∀ {Γ} {s u : G.Tel Γ} → s C.≋ u → B.worlds s ≡ B.worlds u
  cut-path C.same-root = refl
  cut-path (C.same-snoc p e) i = I.extend (cut-path p i)
    (λ ω v → B.convert-family e (I.env (cut-path p i) ω) v i)

  -- A single triangle simultaneously composes every rewritten leaf of a
  -- dependent function or pair. Inside its codomain the earlier value is
  -- still available to the key that selects the next answer type.
  private
    type-triangle : ∀ {Γ a} {A B C : G.Ty Γ a} (e : A G.≅ B) (f : B G.≅ C)
      (γ : D.Env Γ) (x : D.Val a) →
      Square (B.convert-family e γ x) (B.convert-family (S.eq-trans e f) γ x)
        refl (B.convert-family f γ x)
    type-triangle G.eq-name G.eq-name γ v i j = Unit*
    type-triangle (G.eq-reply p) (G.eq-reply q) γ v i j = Answers
      (compPath-filler (D.sound p γ) (D.sound q γ) i j) v
    type-triangle (G.eq-pi e f) (G.eq-pi g h) γ v i j =
      (x : D.Val _) → type-triangle e g γ x i j →
        type-triangle f h (D.extend γ x) (v x) i j
    type-triangle (G.eq-sigma e f) (G.eq-sigma g h) γ v i j =
      Σ (type-triangle e g γ (fst v) i j)
        (λ _ → type-triangle f h (D.extend γ (fst v)) (snd v) i j)

  composition-square : ∀ {Γ} {s u z : G.Tel Γ} (p : s C.≋ u) (q : u C.≋ z) →
    Square (cut-path p) (cut-path (C.ctx-trans p q)) refl (cut-path q)
  composition-square C.same-root C.same-root = refl
  composition-square (C.same-snoc p e) (C.same-snoc q f) i j = I.extend (composition-square p q i j)
    (λ ω v → type-triangle e f (I.env (composition-square p q i j) ω) v i j)
