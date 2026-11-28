{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicArityThinning where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaSoundness as S
import PureLambdaMixedCoherence
import DependentInterfaceGeneratedConversion

-- Removing arity coordinates changes the variables available to code. The
-- world and the evidence family at that world are retained, including all
-- their proof paths. The theorem compares the complete normal packages.
module Model {ℓ} (K T : Type ℓ) where
  module G = DependentInterfaceGeneratedConversion.Model K T
  module M = PureLambdaMixedCoherence.Model K T
  module I = G.I
  module D = G.D

  module Along {Γ Δ a} (r : L.Ren Γ Δ) (Ω : I.Context Δ) (A : I.Family Ω a) where
    restricted : I.Context Γ
    restricted = I.context (I.World Ω) (λ γ → D.renEnv r (I.env Ω γ))

    module Small = G.N.At restricted A
    module Full = G.N.At Ω A
    module Coherent = G.At Ω A

    expand : Small.Raw → Full.Raw
    expand (t , h) = L.rename r t , λ γ → subst (A γ) (sym (D.rename-eval r t (I.env Ω γ))) (h γ)

    compatible : ∀ {x y} → Small.Compatible x y → Full.Compatible (expand x) (expand y)
    compatible (e , h) = St.rename-eq r e , λ i γ →
      subst (A γ) (λ j → M.rename-square r e (I.env Ω γ) (~ j) i) (h i γ)

    normal : Small.Normal → Full.Normal
    normal (n , h) = L.renNf r n , subst Full.Proof (S.rename-embed r n) (snd (expand (L.embed n , h)))

    emit : (n : Small.Normal) → expand (Small.emit n) ≡ Full.emit (normal n)
    emit (n , h) i = S.rename-embed r n i ,
      subst-filler Full.Proof (S.rename-embed r n) (snd (expand (L.embed n , h))) i

    commutes : (x : Small.Raw) → Full.normalize (expand x) ≡ normal (Small.normalize x)
    commutes x = Coherent.preserves (compatible step) ∙ cong Full.normalize (emit (Small.normalize x))
      ∙ Coherent.stable (normal (Small.normalize x))
      where
      step : Small.Compatible x (Small.emit (Small.normalize x))
      step = S.normalizes (fst x) , λ i γ →
        subst-filler (A γ) (D.normalization (fst x) (I.env restricted γ)) (snd x γ) i
