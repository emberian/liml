{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFunctionEta where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeReadback as R
import GenerativeTelescope as S
import GenerativeWarrantInterpretation
import GenerativeFunctionEtaAt

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries)
  open GenerativeFunctionEtaAt.Model.At K T Answers using () renaming (eta to at-pi)

  -- Eliminate the family before introducing its resident. The obligation
  -- stays indexed by exactly the reconstructed source and its run path.
  module Shape {Γ a b} {s : S.Tel Γ} {f : L.Term Γ (a L.⇒ b)} (V : S.Valid s) where
    Goal : S.Ty Γ (a L.⇒ b) → Type ℓ
    Goal A = (d : S.Has s A f) → Carries {s = s} {A} (L.eq-eta f) d (R.function-eta V d)

    arity : (A : S.Ty Γ a) (F : S.Ty (Γ L.▻ a) b) → Goal (S.pi A F)
    arity A F d ρ η = at-pi {Γ} {a} {b} {s} {A} {F} {f} V d ρ η

    every : (A : S.Ty Γ (a L.⇒ b)) → Goal A
    every (S.pi A F) = arity A F

  function-eta : ∀ {Γ a b} {s : S.Tel Γ} {A : S.Ty Γ (a L.⇒ b)} {f}
    (V : S.Valid s) (d : S.Has s A f) → Carries {s = s} {A} (L.eq-eta f) d (R.function-eta V d)
  function-eta {A = A} V d = Shape.every V A d
