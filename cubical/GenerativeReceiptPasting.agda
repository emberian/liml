{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReceiptPasting where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeEmbedding
import GenerativeFamilyChart
import GenerativeWarrants
import PureLambdaNormal as L
import PureLambdaDirected as P
import PureLambdaEquations as E

-- Compare two independent executions via their respective normal forms.
-- Both coordinates of a receipt (the declared family and the value in
-- that family) can travel while its actual evidence stays displayed.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module F = GenerativeFamilyChart.Model K T Answers
  module H = F.H
  module W = GenerativeWarrants.Model K T Answers
  module D = W.D

  module At {Γ a} {s u : G.Tel Γ} {A B′ : G.Ty Γ a} (q : A G.≅ B′)
    (ρ : D.Env Γ) (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) where
    private
      w : H.C.World
      w = Γ , ρ

      name : (Y : G.Ty Γ a) (t : L.Term Γ a) → F.Point w a
      name Y t = F.tagged Y (H.context ρ) , H.graphedTerm t ρ

      change : F.tagged A (H.context ρ) ≡ F.tagged B′ (H.context ρ)
      change i = (λ x → B.convert-family q ρ x i) , F.conv q (H.context ρ) i

      edge : (Y : G.Ty Γ a) (t : L.Term Γ a) → name Y t ≡ name Y (L.embed (L.nf t))
      edge Y t i = F.tagged Y (H.context ρ) , H.graphedSound (P.equation (P.normalize t)) ρ i

      middle : {n m : L.Nf Γ a} → n ≡ m → name A (L.embed n) ≡ name B′ (L.embed m)
      middle p i = change i , H.graphedTerm (L.embed (p i)) ρ

      Pay : F.Point w a → Type ℓ
      Pay = F.Warrant {w} {a}

    Common : Type ℓ
    Common = (n : L.Nf Γ a) (h : G.Has s A (L.embed n)) (k : G.Has u B′ (L.embed n)) →
      PathP (λ i → B.convert-family q ρ (D.eval (L.embed n) ρ) i)
        (W.evalW h ρ η) (W.evalW k ρ ξ)

    private
      join : Common → {n m : L.Nf Γ a} (p : n ≡ m) (h : G.Has s A (L.embed n))
        (k : G.Has u B′ (L.embed m)) →
        PathP (λ i → Pay (middle p i)) (W.evalW h ρ η) (W.evalW k ρ ξ)
      join cmp {n} p h = J (λ m e → (k : G.Has u B′ (L.embed m)) →
        PathP (λ i → Pay (middle e i)) (W.evalW h ρ η) (W.evalW k ρ ξ)) (cmp n h) p

    paste : {t v : L.Term Γ a} (e : t L.≈ v)
      (h : G.Has s A t) (k : G.Has u B′ v)
      (h′ : G.Has s A (L.embed (L.nf t))) (k′ : G.Has u B′ (L.embed (L.nf v))) →
      PathP (λ i → Pay (edge A t i)) (W.evalW h ρ η) (W.evalW h′ ρ η) →
      PathP (λ i → Pay (edge B′ v i)) (W.evalW k ρ ξ) (W.evalW k′ ρ ξ) →
      Common →
      PathP (λ i → B.convert-family q ρ (D.sound e ρ i) i) (W.evalW h ρ η) (W.evalW k ρ ξ)
    paste {t} {v} e h k h′ k′ lhs rhs cmp =
      subst (λ p → PathP (λ i → Pay (p i)) (W.evalW h ρ η) (W.evalW k ρ ξ))
        (F.pointSet w a _ _ (edge A t ∙ middle c ∙ sym (edge B′ v)) direct)
        (compPathP' {B = Pay} {p = edge A t} {q = middle c ∙ sym (edge B′ v)} lhs
          (compPathP' {B = Pay} {p = middle c} {q = sym (edge B′ v)}
            (join cmp c h′ k′) (λ i → rhs (~ i))))
      where
      c = E.nf-invariant e
      direct : name A t ≡ name B′ v
      direct i = change i , H.graphedSound e ρ i
