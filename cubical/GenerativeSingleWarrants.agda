{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSingleWarrants where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeAtCoherence
import GenerativeConversionCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module E = GenerativeConversionCoherence.Model K T Answers
  module U = GenerativeAtCoherence.Model K T Answers
  module W = GenerativeWarrants.Model K T Answers
  module F = GenerativeFamilyChart.Model K T Answers
  module B = W.B
  module D = B.D

  private
    variable
      Γ : L.Ctx
      a b : L.Ty
      s : S.Tel Γ
      A : S.Ty Γ a

  retag-warrant : ∀ {A′ : S.Ty Γ a} {t} (p : A ≡ A′) (h : S.Has s A t)
    (ρ : D.Env _) (η : W.WEnv s ρ) →
    W.evalW (Z.retag p h) ρ η ≡ transport (λ i → B.El (p i) ρ (D.eval t ρ)) (W.evalW h ρ η)
  retag-warrant {s = s} {t = t} p h ρ η = J
    (λ U q → W.evalW (Z.retag q h) ρ η ≡ transport (λ i → B.El (q i) ρ (D.eval t ρ)) (W.evalW h ρ η))
    (cong (λ d → W.evalW d ρ η) (substRefl {B = λ U → S.Has s U t} h) ∙ sym (transportRefl (W.evalW h ρ η))) p

  -- The term at the most recent binder and all older handles must meet
  -- the SAME specialization square. The two routes include the particular
  -- syntactic at-wk identification and the semantic weakening of a receipt.
  open-weaken : (A : S.Ty Γ b) (x : L.Term Γ a) (ρ : D.Env Γ) (v : D.Val b) (h : B.El A ρ v) →
    PathP (λ i → W.atLine (S.wkTy A) x ρ v i)
      (transport (λ j → B.El (C.at-wk A x (~ j)) ρ v) h)
      (transport (sym (W.wkLine A ρ (D.eval x ρ) v)) h)
  open-weaken {Γ = Γ} {b = b} A x ρ v h i = transport (λ j → fst (square i j) v) h
    where
    w : F.H.C.World
    w = Γ , ρ
    η : F.G.Env⁺ w ρ
    η = F.H.context ρ
    square = isSet→SquareP (λ _ _ → F.graphSet w b)
      (λ j → B.El (C.at-wk A x (~ j)) ρ , F.chart (C.at-wk A x (~ j)) η)
      (sym (U.wk-edge A η (D.eval x ρ) (F.G.eval⁺ x η)))
      refl (U.at-edge (S.wkTy A) x η)

  at-convert : ∀ {Γ a b} {A C′ : S.Ty (Γ L.▻ a) b} (t : L.Term Γ a) (e : A S.≅ C′)
    (ρ : D.Env Γ) (v : D.Val b) →
    Square (B.convert-family (C.sub-eq (L.single t) e) ρ v)
      (B.convert-family e (D.extend ρ (D.eval t ρ)) v) (W.atLine A t ρ v) (W.atLine C′ t ρ v)
  at-convert t e ρ v = E.sub-square (L.single t) e ρ (D.extend ρ (D.eval t ρ))
    (λ z → sym (D.single-extend t ρ z)) v

  single-vars : ∀ {x : L.Term Γ a} {s : S.Tel Γ} {A : S.Ty Γ a}
    (d : S.Has s A x) (ρ : D.Env _) (η : W.WEnv s ρ) {c} (v : L.Var (Γ L.▻ a) c) →
    PathP (λ i → B.sub-family (L.single x) (S.lookup (S.snoc s A) v) ρ (D.extend ρ (D.eval x ρ))
      (λ z → sym (D.single-extend x ρ z)) (D.single-extend x ρ v (~ i)) i)
      (W.evalW (Z.singleMap d v) ρ η) (W.extendW η (W.evalW d ρ η) v)
  single-vars {x = x} {A = A} d ρ η L.vz =
    retag-warrant (sym (C.at-wk A x)) d ρ η ◁ open-weaken A x ρ _ (W.evalW d ρ η)
  single-vars {x = x} {s} d ρ η (L.vs v) =
    retag-warrant {s = s} (sym (C.at-wk (S.lookup s v) x)) (S.var v) ρ η ◁ open-weaken (S.lookup s v) x ρ _ (η v)
