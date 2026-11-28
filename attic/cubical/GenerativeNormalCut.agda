{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalCut where

open import Cubical.Foundations.Prelude hiding (Sub)
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeTelescopeReadback as N
import GenerativeEmbedding
import DependentInterface
import GenerativeTelescopeTransport

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module B = GenerativeEmbedding.Model K T Answers using (worlds)
  private module I = DependentInterface.Model K T using (Map; compose; identity)
  private module R = GenerativeTelescopeTransport.Model K T Answers using (cut-path; cut-id; cut-agrees; recut; recut-compose; along)

  private
    literal : ∀ {Γ} {s u : G.Tel Γ} → s ≡ u → s C.≋ u
    literal {s = s} p = subst (s C.≋_) p (C.ctx-refl s)

    literal-cut : ∀ {Γ} {s u : G.Tel Γ} (p : s ≡ u) → R.cut-path (literal p) ≡ cong B.worlds p
    literal-cut {s = s} = J (λ u p → R.cut-path (literal p) ≡ cong B.worlds p)
      (cong R.cut-path (substRefl {B = s C.≋_} (C.ctx-refl s)) ∙ R.cut-id s)

  -- The normal telescope records each family's normalized open key in
  -- order. A conversion of source telescopes yields literal equality of
  -- these fully written normal telescopes.
  normal-line : ∀ {Γ} {s u : G.Tel Γ} → s C.≋ u → N.normal s ≡ N.normal u
  normal-line {Γ} p = cong (N.emit Γ) (N.invariant p)

  normalize : ∀ {Γ} (s : G.Tel Γ) → I.Map (B.worlds s) (B.worlds (N.normal s))
  normalize s = R.recut (N.sound s)

  -- The square compares complete tracked maps. Both ways of normalizing
  -- therefore transport world-dependent warrants at the same displayed
  -- route, regardless of how the author derived the original conversion.
  natural : ∀ {Γ} {s u : G.Tel Γ} (p : s C.≋ u) →
    I.compose (R.recut p) (normalize u) ≡
    I.compose (normalize s) (R.along (cong B.worlds (normal-line p)))
  natural {s = s} {u} p = sym (R.recut-compose p (N.sound u))
    ∙ cong R.along (R.cut-agrees (C.ctx-trans p (N.sound u))
                                 (C.ctx-trans (N.sound s) (literal n)))
    ∙ R.recut-compose (N.sound s) (literal n)
    ∙ cong (I.compose (normalize s)) (cong R.along (literal-cut n))
    where n = normal-line p
