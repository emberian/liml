{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeUnpinnedCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSupportOverlap as Inter
import GenerativeSubscopeChart as Route
import GenerativeCaptureSquare
import GenerativeWorldSquare as Q
import GenerativeMaskDescent as Descent
open import GenerativeSupportClosure using (Closed)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module World = GenerativeCaptureSquare.Model Key Ticket Answers using (module At; module D; module Sem; module Field)

  private
    module Layer {Γ a} (s : C.ScopeCode Γ) (B : N.FormCode Γ a) (m n : M.Mask Γ)
      (h : Closed s m) (k : Closed s n) (prior : World.At.Chart s m n h k) where
      module P = World.At s m n h k using (Chart; U; W; E; C′; all; shared; ru; rw; re; rc)
      module Old = P.Chart prior using (square; uw; ue; wc; ec)
      module X = Q.Extend Old.square (World.D.Val a) using (west-only; east-only; both)
      module F = World.Field B using (Fee; change)
      base = M.usedF B

      -- A slot read only in the western frame can depend on any earlier
      -- retained western value. Its fee at the union is reindexed there.
      module West (p : base M.⊆ m) where
        up = M.trans base m P.all p (M.left m n)
        PU = λ (u : P.U) → F.Fee P.all up (P.ru u)
        PW = λ (w : P.W) → F.Fee m p (P.rw w)
        result : Q.Square _ _ _ _
        result = X.west-only PU PW (λ u → F.change m P.all (M.left m n) p up
          (P.ru u) (P.rw (Q.west Old.square u)) (Old.uw u))

        layer : World.At.Chart (C.snocC s B) (M.mark m true) (M.mark n false) (h , p) k
        layer .World.At.Chart.square = result
        layer .World.At.Chart.uw u L.vz = refl
        layer .World.At.Chart.uw u (L.vs v) = Old.uw (fst u) v
        layer .World.At.Chart.ue u v = Old.ue (fst u) v
        layer .World.At.Chart.wc w v = Old.wc (fst w) v
        layer .World.At.Chart.ec e v = Old.ec e v

      module East (q : base M.⊆ n) where
        up = M.trans base n P.all q (M.right m n)
        PU = λ (u : P.U) → F.Fee P.all up (P.ru u)
        PE = λ (e : P.E) → F.Fee n q (P.re e)
        result : Q.Square _ _ _ _
        result = X.east-only PU PE (λ u → F.change n P.all (M.right m n) q up
          (P.ru u) (P.re (Q.east Old.square u)) (Old.ue u))

        layer : World.At.Chart (C.snocC s B) (M.mark m false) (M.mark n true) h (k , q)
        layer .World.At.Chart.square = result
        layer .World.At.Chart.uw u v = Old.uw (fst u) v
        layer .World.At.Chart.ue u L.vz = refl
        layer .World.At.Chart.ue u (L.vs v) = Old.ue (fst u) v
        layer .World.At.Chart.wc w v = Old.wc w v
        layer .World.At.Chart.ec e v = Old.ec (fst e) v

      module Both (p : base M.⊆ m) (q : base M.⊆ n) where
        up = M.trans base m P.all p (M.left m n)
        mid = Inter.bounds base m n p q
        PU = λ (u : P.U) → F.Fee P.all up (P.ru u)
        PW = λ (w : P.W) → F.Fee m p (P.rw w)
        PE = λ (e : P.E) → F.Fee n q (P.re e)
        PC = λ (c : P.C′) → F.Fee P.shared mid (P.rc c)

        result : Q.Square _ _ _ _
        result = X.both PU PW PE PC
          (λ u → F.change m P.all (M.left m n) p up (P.ru u) (P.rw (Q.west Old.square u)) (Old.uw u))
          (λ w → F.change P.shared m (Route.meet-left m n) mid p (P.rw w) (P.rc (Q.left Old.square w)) (Old.wc w))
          (λ e → F.change P.shared n (Route.meet-right m n) mid q (P.re e) (P.rc (Q.right Old.square e)) (Old.ec e))

        layer : World.At.Chart (C.snocC s B) (M.mark m true) (M.mark n true) (h , p) (k , q)
        layer .World.At.Chart.square = result
        layer .World.At.Chart.uw u L.vz = refl
        layer .World.At.Chart.uw u (L.vs v) = Old.uw (fst u) v
        layer .World.At.Chart.ue u L.vz = refl
        layer .World.At.Chart.ue u (L.vs v) = Old.ue (fst u) v
        layer .World.At.Chart.wc w L.vz = refl
        layer .World.At.Chart.wc w (L.vs v) = Old.wc (fst w) v
        layer .World.At.Chart.ec e L.vz = refl
        layer .World.At.Chart.ec e (L.vs v) = Old.ec (fst e) v

  build : ∀ {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) → World.At.Chart s m n h k
  build C.rootC M.nil M.nil h k = World.At.chart (Q.square (λ _ → tt*) (λ _ → tt*)
    (isoToEquiv (iso (λ _ → (tt* , tt*) , refl) (λ _ → tt*) (λ _ → refl) (λ _ → refl))))
    (λ _ ()) (λ _ ()) (λ _ ()) (λ _ ())
  build (C.snocC s B) (M.mark m false) (M.mark n false) h k =
    World.At.chart Prev.square Prev.uw Prev.ue Prev.wc Prev.ec
    where module Prev = World.At.Chart (build s m n h k)
  build (C.snocC s B) (M.mark m true) (M.mark n false) (h , p) k =
    Layer.West.layer s B m n h k (build s m n h k) p
  build (C.snocC s B) (M.mark m false) (M.mark n true) h (k , q) =
    Layer.East.layer s B m n h k (build s m n h k) q
  build (C.snocC s B) (M.mark m true) (M.mark n true) (h , p) (k , q) =
    Layer.Both.layer s B m n h k (build s m n h k) p q

  module Branches {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    open World.At s m n h k public using (U; W; E; C′)
    private module Built = World.At.Chart (build s m n h k)
    open Built public using (uw; ue; wc; ec)
    open Q.Square Built.square public using (left; right; west; east; track; glue)
    open Descent.Reconcile left right glue public using (views; residual)

    -- Two independently captured live worlds, with arbitrary erased
    -- values and higher proof objects. Only the path on their shared view
    -- is supplied. This never chooses values or grants for omitted slots.
    regraft : (x : W) (y : E) → left x ≡ right y → fiber views (x , y)
    regraft x y = invEq (residual x y)
