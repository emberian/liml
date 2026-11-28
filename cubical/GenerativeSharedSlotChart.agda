{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSharedSlotChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; secEq; fiber)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (true)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeCaptureSquare
import GenerativeUnpinnedCapture
import GenerativeWorldSquare as Q
import GenerativeSubscopeChart as Route
import GenerativeSupportMask as M
import GenerativeSupportOverlap as Inter
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Law = GenerativeUnpinnedCapture.Model Key Ticket Answers using (build; module Branches)
    module Model = GenerativeCaptureSquare.Model Key Ticket Answers using (module At; module D; module Field)
    module D = Model.D using (Val)

  module Newest {Γ a} (s : C.ScopeCode Γ) (B : N.FormCode Γ a) (m n : M.Mask Γ)
    (h : Closed s m) (k : Closed s n) (p : M.usedF B M.⊆ m) (q : M.usedF B M.⊆ n) where
    private
      module Prev = Model.At s m n h k using (Chart; W; E; rw; re; rc)
      module Old = Prev.Chart (Law.build s m n h k) using (square; wc; ec)
      module F = Model.Field B using (Fee; change)
      module J = Law.Branches (C.snocC s B) (M.mark m true) (M.mark n true) (h , p) (k , q)
        using (W; E; C′; left; right; views; residual)
      common = Inter.meet m n
      kept = Inter.bounds (M.usedF B) m n p q

    module Arrivals (w : Prev.W) (e : Prev.E) (v z : D.Val a) where
      WestFee = F.Fee common kept (Prev.rc (Q.left Old.square w)) v
      EastFee = F.Fee common kept (Prev.rc (Q.right Old.square e)) z
      private
        left-chart = F.change common m (Route.meet-left m n) kept p (Prev.rw w)
          (Prev.rc (Q.left Old.square w)) (Old.wc w) v
        right-chart = F.change common n (Route.meet-right m n) kept q (Prev.re e)
          (Prev.rc (Q.right Old.square e)) (Old.ec e) z

      abstract
        prepare-west : WestFee → J.W
        prepare-west p = w , v , invEq left-chart p

        prepare-east : EastFee → J.E
        prepare-east q = e , z , invEq right-chart q

        landed-west : (p : WestFee) → J.left (prepare-west p) ≡ (Q.left Old.square w , v , p)
        landed-west p i = Q.left Old.square w , v , secEq left-chart p i

        landed-east : (q : EastFee) → J.right (prepare-east q) ≡ (Q.right Old.square e , z , q)
        landed-east q i = Q.right Old.square e , z , secEq right-chart q i

      Merges : WestFee → EastFee → Type ℓ
      Merges p q = fiber J.views (prepare-west p , prepare-east q)

      Shared = J.C′
      west-end : WestFee → Shared
      west-end p = Q.left Old.square w , v , p
      east-end : EastFee → Shared
      east-end q = Q.right Old.square e , z , q

      abstract
        compare : (p : WestFee) (q : EastFee) → Merges p q ≃ (west-end p ≡ east-end q)
        compare p q = J.residual (prepare-west p) (prepare-east q)
          ∙ₑ pathToEquiv (λ i → Path Shared (landed-west p i) (landed-east q i))
