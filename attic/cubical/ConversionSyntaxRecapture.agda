{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxRecapture where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import ReflectedRelationBase as B
import ConversionSyntaxCapture
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import ConversionSyntaxReplayPrefix

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  module Src = C.Source Atom Edge

  module At {m} (G H : O.Ground m) (rel : O.GroundRel G H m) where
    module D = ConversionSyntaxRelation.Over.For Atom Edge G H rel
    module L = ConversionSyntaxCapture.Over.At Atom Edge m G using (module H; module Source; restore)
    module R = ConversionSyntaxCapture.Over.At Atom Edge m H using (module H; module Source; restore)
    module Bisim = ConversionSyntaxReplayPrefix.Between D.L.signature D.R.signature

    module Run {Γ x a} (s : Src.Code Γ x a) {γ δ} (e : D.K.envR Γ γ δ) where
      module Z = D.T a {γ} {δ} e
      module X = Bisim.Lifted D.bridge
        {A = λ z → D.L.M.El a (γ , z)} {D = λ z → D.R.M.El a (δ , z)} (D.Old.resultR a {γ} {δ} e)
      comparison = D.fundamental s {γ} {δ} e

      module Cut (n : ℕ) (α : L.H.Trace n (D.L.run s γ)) (β : R.H.Trace n (D.R.run s δ))
                 (h : X.PrefixR n comparison α β) where
        module Before = L.Source s γ n α
        module After = R.Source s δ n β

        -- Both sides contain actual generated machine instructions and
        -- recorded rows. The cut witness retains the chosen paired replies.
        reached = X.cutR n comparison α β h
        restored : Z.ProgramR reached (L.restore Before.saved) (R.restore After.saved)
        restored = transport (λ i → Z.ProgramR reached
          (Before.original-residual (~ i)) (After.original-residual (~ i))) (X.residualR n comparison α β h)
