{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestClockSheetSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1.Base as C using (S¹; base)
import CircleAutomorphismSheets as Ck

open import ReflectedSheetBoundary public

-- Reify a comparison of written routes as a nested object-language
-- identity term. The reflected judgment resident uses the same reifier.
emit : ℤ → Written
emit n = Cell.emit (C.intLoop n)

opens : (n : ℤ) → fst unseal (M.val (emit n) tt*) ≡ Ck.write n
opens n = cong (fst unseal) (At.cell-line (C.intLoop n)) ∙ fromPathP
  {A = λ i → route-line base i ≡ route-line base i} (λ i j → route-line (C.intLoop n j) i)

archive : ∀ {Γ} → ℤ → L.Tm Γ (L.codeT L.empty SheetType)
archive n = L.box L.empty (emit n)

open-sheet : ∀ {Γ} → ℤ → L.Tm Γ (L.pull SheetType L.terminal)
open-sheet n = L.splice (archive n) L.terminal

-- Every received proof, including a term authored by another program,
-- has exactly an integer as its interpretation at this installed clock.
open import Cubical.Foundations.Equiv using (_∙ₑ_)
classify : Sem ≃ ℤ
classify = unseal ∙ₑ Ck.classify

count : (n : ℤ) → fst classify (M.val (emit n) tt*) ≡ n
count n = cong (fst Ck.classify) (opens n) ∙ Ck.count n

-- Any semantic proof at this boundary can be written and read back.
-- Supplying the endpoints explicitly avoids higher-order unification of
-- the entire interpreted QIIT when using injectivity of classification.
quote-sheet : Sem → Written
quote-sheet x = emit (fst classify x)

section : (x : Sem) → M.val (quote-sheet x) tt* ≡ x
section x = invEq (congEquiv {x = M.val (quote-sheet x) tt*} {y = x} classify)
  (count (fst classify x))

normal : (t : Written) → M.val (quote-sheet (M.val t tt*)) tt* ≡ M.val t tt*
normal t = section (M.val t tt*)
