{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestClockSheets where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Int.Base using (ℤ)
import ReflectedRequestClockSheetSource as S
import RequestClockSheets as R
import RequestClockSheetGrowth as G
open S using (module L; module M; Written; Sem; SheetType; emit; archive; open-sheet)

-- Evaluating the received nested proof selects a live transport of the
-- independently delivered resident reply and the continuation that returns it.
install : Sem → R.LiveSheet
install q = cong (cong R.screen) (fst S.unseal q)

acts : (n : ℤ) → install (M.val (emit n) tt*) ≡ R.live n
acts n = cong (cong (cong R.screen)) (S.opens n)

resumed : ∀ {Γ} (γ : M.Env Γ) (n : ℤ) → install (M.val (open-sheet {Γ} n) γ) ≡ R.live n
resumed γ n = acts n

returns : ∀ {Γ} (γ : M.Env Γ) (n : ℤ) →
  R.read-delivery (install (M.val (open-sheet {Γ} n) γ)) ≡ n
returns {Γ} γ n = cong R.read-delivery (resumed {Γ} γ n) ∙ R.delivers n

-- The result for arbitrary closed proofs follows from classification of
-- the specified semantics. Source terms can have additional syntactic paths.
observe : (t : Written) → R.read-delivery (install (M.val t tt*)) ≡ fst S.classify (M.val t tt*)
observe t = cong (λ x → R.read-delivery (install x)) (sym (S.normal t)) ∙ returns {L.empty} tt* (fst S.classify (M.val t tt*))

after-growth : ∀ {Γ} (γ : M.Env Γ) (n : ℤ) →
  G.read (cong G.G.old (R.delivered-loop (install (M.val (open-sheet {Γ} n) γ)))) ≡ G.odd n
after-growth {Γ} γ n = cong (λ s → G.read (cong G.G.old (R.delivered-loop s))) (resumed {Γ} γ n) ∙ G.read-grown n

separates : ∀ {Γ} (γ : M.Env Γ) (m n : ℤ) → open-sheet {Γ} m ≡ open-sheet {Γ} n → m ≡ n
separates {Γ} γ m n eq = sym (returns {Γ} γ m)
  ∙ cong (λ (t : L.Tm Γ (L.pull SheetType L.terminal)) → R.read-delivery (install (M.val t γ))) eq
  ∙ returns {Γ} γ n
