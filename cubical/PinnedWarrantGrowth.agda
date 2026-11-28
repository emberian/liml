{-# OPTIONS --cubical --safe --guardedness #-}
module PinnedWarrantGrowth where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; secEq; equivFun; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Empty.Base using (⊥)
import InteractionFoliationRecovery as Recovery
import PinnedWarrantMonodromy
import PureLambdaSyntax as L

module Model {ℓ} (K T : Type ℓ) where
  module M = PinnedWarrantMonodromy.Model K T
  module I = M.I

  module Change {Γ Δ a} (U : I.Context Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ)
    (m : I.World Ω → I.World U) (A : I.Family U a)
    (H : Type ℓ) (report : H → I.World Ω) where
    -- Each old recording names its receiving world at the new cut.
    -- report may miss worlds and may identify several old recordings.
    historical : I.Context Δ
    historical = I.context H (λ h → I.env Ω (report h))

    module Now = M.At U Ω σ m A
    module Then = M.At U historical σ (λ h → m (report h)) A

    trace : Now.Track → Then.Track
    trace p h = p (report h)

    module Package (p q : Now.Track) (n : Now.O.Normal) where
      Current = Now.resume p n ≡ Now.resume q n
      Recorded = Then.resume (trace p) n ≡ Then.resume (trace q) n
      Fix = Now.fixes-at p q (Now.O.emit n)

      current = Now.archive-exact p q n
      historical-result = Then.archive-exact (trace p) (trace q) n
      module R = Recovery.Along report Fix (λ h → Fix (report h)) (λ _ z → z)

      -- Read precisely the old worlds out of a proof comparing the two
      -- complete saved packages. Both ends retain the chosen clock tracks.
      replay : Current → Recorded
      replay e = invEq historical-result (R.restrict (equivFun current e))

      exact : (old : Recorded) → fiber replay old ≃
        ((w : I.World Ω) → R.Payment (equivFun historical-result old) w)
      exact old = Σ-cong-equiv-fst
          {B = λ z → invEq historical-result (R.restrict z) ≡ old} current
        ∙ₑ Σ-cong-equiv-snd (λ z → congEquiv historical-result
          ∙ₑ compPathlEquiv (sym (secEq historical-result (R.restrict z))))
        ∙ₑ R.exact (equivFun historical-result old)

      -- With an empty historical fiber the whole fixed-point path is due.
      -- At a merge the same fixed-point path must reproduce every old
      -- comparison after transport along that recording's actual origin path.
      fresh : (old : Recorded) (w : I.World Ω) → (fiber report w → ⊥) →
        R.Payment (equivFun historical-result old) w ≃ Fix w
      fresh old = R.fresh (equivFun historical-result old)
