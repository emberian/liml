{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaFullCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetRetract; isSet→SquareP)
import PureLambdaNormal as L
import PureLambdaDenotation
import PureLambdaInfinitaryChart
import PureLambdaKripkeSound
import PureLambdaSoundness as N
import PureLambdaEquations as E

module Model {ℓ} (K T : Type ℓ) where
  module C = PureLambdaInfinitaryChart.Model K T
  open C
  module G = PureLambdaKripkeSound.Model K T World Name (λ w → Repr w L.key) (λ w → Repr w L.ticket)

  includeName : (w : World) (a : L.Ty) (x : D.Val a) → G.Hom w (freshWorld w a x)
  G.run (includeName w a x) (v , p) = L.vs v , p

  freshName : (w : World) (a : L.Ty) (x : D.Val a) → Name (freshWorld w a x) a x
  freshName w a x = L.vz , refl

  Reach : World → (a : L.Ty) → D.Val a → Type ℓ
  Reach w a x = ∀ {v} → G.Hom w v → Repr v a x

  -- A usable variable supplies a name in every future world. An application
  -- can therefore quote an argument at the precise world where it is needed.
  mutual
    reflect : ∀ a {w x} → Reach w a x → G.P w a x
    reflect L.key h r = h r
    reflect L.ticket h r = h r
    reflect (a L.⊗ b) h r = reflect a (λ s → proj₁ (h s)) r , reflect b (λ s → proj₂ (h s)) r
    reflect (a L.⇒ b) h r x u =
      reflect b (λ s → applied (h (G.thenH r s)) (reify a (λ q → u (G.thenH s q)))) G.idH

    reify : ∀ a {w x} → G.P w a x → Repr w a x
    reify L.key h = h G.idH
    reify L.ticket h = h G.idH
    reify (a L.⊗ b) h = paired (reify a (λ s → fst (h s))) (reify b (λ s → snd (h s)))
    reify (a L.⇒ b) {w} h = abstracted λ x →
      reify b (λ s → h (G.thenH (includeName w a x) s) x
        (reflect a (λ q → named (G.run (G.thenH s q) (freshName w a x)))))

  context : ∀ {Γ} (γ : D.Env Γ) → G.Env⁺ (Γ , γ) γ
  context γ {a} v = reflect a (λ s → named (G.run s (v , refl)))

  Graph : World → L.Ty → Type ℓ
  Graph w a = Σ[ x ∈ D.Val a ] Repr w a x

  graphSet : ∀ w a → isSet (Graph w a)
  graphSet w a = isSetRetract (λ z → fst (snd z)) (λ c → val c , c , refl)
    (λ { (x , c , p) i → p i , c , (λ j → p (i ∧ j)) }) (codeSet w a)

  graphedTerm : ∀ {Γ a} (t : L.Term Γ a) (γ : D.Env Γ) → Graph (Γ , γ) a
  graphedTerm {a = a} t γ = D.eval t γ , reify a (G.eval⁺ t (context γ))

  graphedSound : ∀ {Γ a} {t u : L.Term Γ a} (e : t L.≈ u) (γ : D.Env Γ) →
    graphedTerm t γ ≡ graphedTerm u γ
  graphedSound {a = a} e γ i = D.sound e γ i , reify a (G.sound⁺ e (context γ) i)

  -- Coherence is a property of the interpreted generators. The path spaces
  -- of the semantic carriers and the spaces of external clock routes are free.
  all-derivations : ∀ {Γ a} {t u : L.Term Γ a} (e d : t L.≈ u) (γ : D.Env Γ) →
    D.sound e γ ≡ D.sound d γ
  all-derivations {Γ} {a} e d γ = cong (cong fst)
    (graphSet (Γ , γ) a _ _ (graphedSound e γ) (graphedSound d γ))

  normalization-square : ∀ {Γ a} {t u : L.Term Γ a} (e : t L.≈ u) (γ : D.Env Γ) →
    Square (D.sound e γ) (cong (λ n → D.eval (L.embed n) γ) (E.nf-invariant e))
      (D.normalization t γ) (D.normalization u γ)
  normalization-square {Γ} {a} {t} {u} e γ i j = fst (sq i j)
    where
    sq = isSet→SquareP (λ _ _ → graphSet (Γ , γ) a) (graphedSound e γ)
      (cong (λ n → graphedTerm (L.embed n) γ) (E.nf-invariant e))
      (graphedSound (N.normalizes t) γ) (graphedSound (N.normalizes u) γ)

