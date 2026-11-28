{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalizedForms where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeNormalClassification
import GenerativeWarrantNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantNormalization.Model K T Answers using (laws)

  module Family {Γ a} {s : G.Tel Γ} (V : G.Valid s) (A : G.Ty Γ a) where
    private module Forms = GenerativeNormalClassification.Model.Family K T Answers V A using (normal; module Checked)
    open Forms public using (normal)
    open Forms.Checked laws public using (classify; reflect; step; rejoin; repeat)
