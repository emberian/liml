{-# OPTIONS --cubical --safe --guardedness #-}
module PinnedWarrantGrowth where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq; equivFun; fiber)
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

      current = Now.Compare.assemble p q (Now.O.emit n)
      historical-result = Then.Compare.assemble (trace p) (trace q) (Then.O.emit n)
      module R = Recovery.Along report Fix (λ h → Fix (report h)) (λ _ z → z)

      -- The implementation literally projects the saved warrant in each
      -- recorded world; the normal code is shared. Taking its action on
      -- paths replays a whole comparison between two archived programs.
      project : Now.B.Normal → Then.B.Normal
      project (code , evidence) = code , λ h → evidence (report h)

      replay : Current → Recorded
      replay = cong project

      pointwise : (z : Now.fixes p q (Now.O.emit n)) →
        replay (equivFun current z) ≡ equivFun historical-result (R.restrict z)
      pointwise z = refl

      exact : (old : Recorded) → fiber replay old ≃
        ((w : I.World Ω) → R.Payment (invEq historical-result old) w)
      exact old = invEquiv (Σ-cong-equiv-fst {B = λ e → replay e ≡ old} current)
        ∙ₑ Σ-cong-equiv-snd (λ z → compPathlEquiv (sym (pointwise z))
          ∙ₑ congEquiv (invEquiv historical-result)
          ∙ₑ compPathlEquiv (sym (retEq historical-result (R.restrict z))))
        ∙ₑ R.exact (invEq historical-result old)

      -- With an empty historical fiber the whole fixed-point path is due.
      -- At a merge the same fixed-point path must reproduce every old
      -- comparison after transport along that recording's actual origin path.
      fresh : (old : Recorded) (w : I.World Ω) → (fiber report w → ⊥) →
        R.Payment (invEq historical-result old) w ≃ Fix w
      fresh old = R.fresh (invEq historical-result old)
