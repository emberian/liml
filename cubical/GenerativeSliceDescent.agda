{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceDescent where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×)
open import Cubical.Data.Unit.Base using (Unit*; tt; tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotationRenaming as Ren
import GenerativeAnnotatedScope as C
import GenerativeCutRealization
import GenerativeEmbedding
import GenerativeSliceEvidence
import GenerativeSupportMask as M
import GenerativeSupportTerms as Short
import GenerativeSupportOverlap as Inter
open import GenerativeSupportClosure using (Closed)
import GenerativeMaskDescent as Descent

closed-join : ∀ {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) →
  Closed s m → Closed s n → Closed s (M.join m n)
closed-join C.rootC M.nil M.nil _ _ = tt
closed-join (C.snocC s F) (M.mark m false) (M.mark n false) h k = closed-join s m n h k
closed-join (C.snocC s F) (M.mark m true) (M.mark n false) (h , p) k =
  closed-join s m n h k , M.trans (M.usedF F) m (M.join m n) p (M.left m n)
closed-join (C.snocC s F) (M.mark m false) (M.mark n true) h (k , q) =
  closed-join s m n h k , M.trans (M.usedF F) n (M.join m n) q (M.right m n)
closed-join (C.snocC s F) (M.mark m true) (M.mark n true) (h , p) (k , _) =
  closed-join s m n h k , M.trans (M.usedF F) m (M.join m n) p (M.left m n)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module Sem = GenerativeEmbedding.Model Key Ticket Answers using (El; worlds; ren-family; module D; module I)
    module D = Sem.D using (Env; renEnv)
    module I = Sem.I using (env)
    module Cut = GenerativeCutRealization.Model Key Ticket Answers using (Due; pay; module X)
    module Sel = GenerativeSliceEvidence.Model Key Ticket Answers using (visible)
    module F = Descent.Fields ℓ using (Slots; start; add; Pay; left; right; glue)

  -- The shape and value in scope at each declaration determine its
  -- receipt type. The two views can carry different points of this
  -- type at any slot that both keep.
  fields : ∀ {Γ} → C.ScopeCode Γ → D.Env Γ → F.Slots Γ
  fields C.rootC ρ = F.start
  fields (C.snocC s B) ρ = F.add (fields s (Cut.X.tail ρ)) (Sem.El (N.family B) (Cut.X.tail ρ) (ρ L.vz))

  private
    trim : {A : Type ℓ} → (A × Unit* {ℓ}) ≃ A
    trim = isoToEquiv (iso fst (λ a → a , tt*) (λ _ → refl) (λ _ → refl))

  reading : ∀ {Γ} (s : C.ScopeCode Γ) (m : M.Mask Γ) (h : Closed s m) (ρ : D.Env Γ) →
    F.Pay (fields s ρ) m ≃ Cut.Due (Sel.visible s m h) (D.renEnv (M.include m) ρ)
  reading C.rootC M.nil h ρ = idEquiv _
  reading (C.snocC s B) (M.mark m false) h ρ = trim ∙ₑ reading s m h (Cut.X.tail ρ)
  reading (C.snocC s B) (M.mark m true) (h , uses) ρ = ≃-× (reading s m h δ) slot
    where
    δ = Cut.X.tail ρ
    x = ρ L.vz
    r = M.include m
    small = Short.scopeF m B uses
    family = cong N.family (sym (snd small)) ∙ Ren.form r (fst small)
    slot = pathToEquiv (cong (λ A → Sem.El A δ x) family ∙
      Sem.ren-family r (N.family (fst small)) δ (D.renEnv r δ) (λ _ → refl) x)

  module At {Γ} (s : C.ScopeCode Γ) (ρ : D.Env Γ) where
    -- A world on a view includes its actual path to the projected raw
    -- environment. All four views refer to the same specified raw run.
    World : (m : M.Mask Γ) → Closed s m → Type ℓ
    World m h = fiber {B = D.Env (M.select m)} (I.env (Sem.worlds (Sel.visible s m h)))
      (D.renEnv (M.include m) ρ)

    chart : (m : M.Mask Γ) (h : Closed s m) → F.Pay (fields s ρ) m ≃ World m h
    chart m h = reading s m h ρ ∙ₑ invEquiv (Cut.pay (Sel.visible s m h) (D.renEnv (M.include m) ρ))

    module Branches (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
      private
        common = Inter.meet m n
        together = M.join m n
        common-ok = Inter.closed-meet s m n h k
        together-ok = closed-join s m n h k
        fs = fields s ρ
        module Meet = Descent.Charts (chart m h) (chart n k) (chart common common-ok)
          (F.left fs m n) (F.right fs m n) using (left; right; move)
      West = World m h
      East = World n k
      Shared = World common common-ok
      Union = World together together-ok
      open Meet public using (left; right)

      -- All compatible pairs of live worlds are effective: their union
      -- contains exactly their two views and a path on the shared cut.
      glue : Union ≃ Descent.Pullback left right
      glue = invEquiv (chart together together-ok) ∙ₑ F.glue fs m n ∙ₑ Meet.move

      open Descent.Reconcile left right glue public using (views; residual)

      -- Choosing a particular comparison is operational data. Regrafting
      -- constructs a union world and paths back to *both* supplied views.
      regraft : (x : West) (y : East) → left x ≡ right y → fiber views (x , y)
      regraft x y = invEq (residual x y)
