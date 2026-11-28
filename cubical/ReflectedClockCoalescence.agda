{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedClockCoalescence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.HITs.S1.Base using (S¹; base)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import CubeAttachment
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as W
import RequestClockSheets as R
import RequestClockSheetGrowth as G

private
  read : S.Written → S.Sem
  read t = S.M.val t tt*

code : S.Written → ℤ
code t = fst S.classify (read t)

-- The old program still runs at every key; the new proposal says its
-- two named transports of the whole suspension must themselves agree.
module Merge (s t : S.Written) where
  module C = CubeAttachment.Attach (fst S.unseal (read s)) (fst S.unseal (read t))
  module P = C.Policy (λ _ → R.P.Program R.Reply S¹)
  Regrafts = fiber P.restrict R.screen

  bills : Regrafts ≃ (W.install (read s) ≡ W.install (read t))
  bills = P.exact R.screen

  needed : Regrafts → code s ≡ code t
  needed h = sym (W.observe s) ∙ cong R.read-delivery (fst bills h) ∙ W.observe t

  restore : code s ≡ code t → Regrafts
  restore e = invEq bills (cong W.install (invEq
    (congEquiv {x = read s} {y = read t} S.classify) e))

  decide : Dec Regrafts
  decide = inspect (discreteℤ (code s) (code t))
    where
    inspect : Dec (code s ≡ code t) → Dec Regrafts
    inspect (yes e) = yes (restore e)
    inspect (no reject) = no (λ h → reject (needed h))

-- A vat projecting the returned value into the grown reply type with a reversing
-- face has a weaker comparison. Compare the actual delivered loops.
projected : S.Written → G.G.old base ≡ G.G.old base
projected t = cong G.G.old (R.delivered-loop (W.install (read t)))

projected-normal : (t : S.Written) → projected t ≡ G.short (G.odd (code t))
projected-normal t = cong (λ x → cong G.G.old (R.delivered-loop (W.install x))) (sym (S.normal t))
  ∙ cong (λ p → cong G.G.old (R.delivered-loop p)) (W.acts (code t))
  ∙ G.normal (code t)

module Visible (s t : S.Written) where
  merge : G.odd (code s) ≡ G.odd (code t) → projected s ≡ projected t
  merge e = projected-normal s ∙ cong G.short e ∙ sym (projected-normal t)

  needed : projected s ≡ projected t → G.odd (code s) ≡ G.odd (code t)
  needed e = sym (G.read-short (G.odd (code s)))
    ∙ cong G.read (sym (projected-normal s) ∙ e ∙ projected-normal t)
    ∙ G.read-short (G.odd (code t))

-- The same two authored programs separate whole-frame regrafting from
-- agreement of the particular projected reply. No new key or reply
-- case is involved in the proposed clock change.
module ZeroAndTwo where
  open import Cubical.Data.Bool.Base using (Bool; true; false)
  open import Cubical.Data.Bool.Properties using (true≢false)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Int.Base using (negsuc)
  open import Cubical.Data.Nat.Base using (zero; suc)

  private
    zero? : ℤ → Bool
    zero? (pos zero) = true
    zero? (pos (suc _)) = false
    zero? (negsuc _) = false
    s = S.emit (pos 0)
    t = S.emit (pos 2)

  whole-denied : Merge.Regrafts s t → ⊥
  whole-denied h = true≢false (cong zero?
    (sym (S.count (pos 0)) ∙ Merge.needed s t h ∙ S.count (pos 2)))

  projected-agrees : projected s ≡ projected t
  projected-agrees = Visible.merge s t
    (cong G.odd (S.count (pos 0)) ∙ sym (cong G.odd (S.count (pos 2))))
