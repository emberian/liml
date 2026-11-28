{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidWarrants where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivΠ; equivΠCod; invEq; retEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeWarrantInterpretation
import GenerativePaidDictionary

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries; module B; module D; module W)
  open GenerativePaidDictionary.Model K T Answers using (run-dictionary; module C)

  module At {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u}
    (V : S.Valid s) (e : t L.≈ u) (h : S.Has s A t) (k : S.Has s A u) where

    -- Observe the actual paid receiver, including the particular result
    -- proof at each endpoint and the base path followed by the program.
    Paid : (δ : D.Env Γ) → C.Due s δ → Type ℓ
    Paid δ due = PathP (λ i → B.El A δ (D.sound e δ i)) (C.run V h δ due) (C.run V k δ due)

    private
      at-input : ∀ {x} {F : S.Ty Γ a} (d : S.Has s F x) (δ : D.Env Γ) (η : W.WEnv s δ) →
        W.evalW d δ η ≡ C.run V d δ (fst (C.dictionary s δ) η)
      at-input d δ η = sym (cong (W.evalW d δ) (retEq dict η)) ∙ sym (run-dictionary V d δ (fst dict η))
        where dict = C.dictionary s δ

    -- This is an equivalence of spaces of displayed conversions. A
    -- receiver can recover a putative semantic certificate from its
    -- action on actual payments, including paths between certificates.
    complete : Carries e h k ≃ ((δ : D.Env Γ) (due : C.Due s δ) → Paid δ due)
    complete = equivΠCod λ (δ : D.Env Γ) → equivΠ {A = W.WEnv s δ} {A' = C.Due s δ} {B = λ η →
      PathP (λ i → B.El A δ (D.sound e δ i)) (W.evalW h δ η) (W.evalW k δ η)}
      {B' = Paid δ} (C.dictionary s δ) λ η → pathToEquiv λ j →
        PathP (λ i → B.El A δ (D.sound e δ i)) (at-input h δ η j) (at-input k δ η j)
