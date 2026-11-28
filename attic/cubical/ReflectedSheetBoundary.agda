{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedSheetBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.HITs.S1.Base as C using (S¹; base)
import ReflectedCalculus as Core
import ReflectedClockCellTerms as Terms
import CircleAutomorphismSheets as Ck

-- Explicit signature of clock faces: one name and a circle of available
-- edge presentations. An installation assigns their action on replies.
module L = Core.Syntax Unit (λ _ _ → S¹) using (Con; empty; Tm; pull; terminal; codeT; box; splice)
module Decl = Terms.Signature Unit (λ _ _ → S¹)
module Source = Decl.At L.empty tt tt
module Cell = Source.Cell base base

Reply : Type₀ → Type₁
Reply t = Lift {j = ℓ-suc ℓ-zero} t

module Installed = Decl.Interpretation Type₀ Reply (λ x _ → x) (λ _ → S¹) (λ _ _ z → ua (Ck.rotate z))
module M = Installed.M
module At = Installed.AtCut {Γ = L.empty} tt* tt tt

open Cell public using (SheetType)
open Source public using (route)
open At public using (route-line)

Written = L.Tm L.empty SheetType
Sem = M.El SheetType tt*

unseal : Sem ≃ (Ck.clock ≡ Ck.clock)
unseal = pathToEquiv (λ i → route-line base i ≡ route-line base i)
