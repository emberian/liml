{-# OPTIONS --cubical --safe --guardedness #-}
module PinnedWarrantMonodromy where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFstIso)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Transport using (substComposite; substSubst⁻)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaNormal as L
import PureLambdaCompare as C
import ExternalCutRealization

module Model {ℓ} (Key Ticket : Type ℓ) where
  module X = ExternalCutRealization.Model Key Ticket
  module I = X.I
  module D = X.D

  -- Fix the written variable substitution and the selected source world.
  -- The only varying input to each run is the observed environment path.
  module At {Γ Δ a} (U : I.Context Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ)
    (m : I.World Ω → I.World U) (A : I.Family U a) where
    module O = X.N.At {a = a} U A
    module B = X.N.At {a = a} Ω (λ ω → A (m ω))
    Track = X.Pin.Tracks U Ω ((λ v → σ v) , m)

    along : Track → I.Map U Ω
    along p = I.map σ m p

    module Run (p : Track) = X.C.Tracked (along p) A

    read : Track → O.Raw → B.Raw
    read p x = I.substitute {A = A} (along p) x

    -- The saved program comes from a particular source term and warrant.
    -- A track takes its normal package all the way to the receiving cut.
    saved : Track → O.Raw → B.Normal
    saved p x = X.N.Substitution.normal-substitute (along p) A (O.normalize x)

    value-line : (p : Track) → (t : L.Term Γ a) → (ω : I.World Ω) →
      D.eval (L.substT σ t) (I.env Ω ω) ≡ D.eval t (I.env U (m ω))
    value-line p t ω = I.value-sub (along p) t ω

    -- Go from the chosen source value back to the receiving one along p,
    -- then forward to the same source value along q. The warrant lives there.
    fixes-at : (p q : Track) → O.Raw → I.World Ω → Type ℓ
    fixes-at p q (t , h) ω =
      subst (A (m ω)) (sym (value-line p t ω) ∙ value-line q t ω) (h (m ω)) ≡ h (m ω)

    fixes : (p q : Track) → O.Raw → Type ℓ
    fixes p q x = (ω : I.World Ω) → fixes-at p q x ω

    module Compare (p q : Track) (x : O.Raw) where
      t = fst x
      out = L.substT σ t
      left = B.normalize (read p x)
      right = B.normalize (read q x)

      -- At a single world, move the old proof of agreement to the raw
      -- comparison, then along the actual normalization route.
      local : (ω : I.World Ω) → fixes-at p q x ω ≃ (snd left ω ≡ snd right ω)
      local ω = invEquiv to-fixed
        ∙ₑ congEquiv (pathToEquiv (cong F (D.normalization out (I.env Ω ω))))
        where
        F = A (m ω)
        w = snd x (m ω)
        lp = value-line p t ω
        lq = value-line q t ω
        to-fixed : (snd (read p x) ω ≡ snd (read q x) ω) ≃ fixes-at p q x ω
        to-fixed = congEquiv (pathToEquiv (cong F lq))
          ∙ₑ compPathrEquiv (substSubst⁻ F lq w)
          ∙ₑ compPathlEquiv (substComposite F (sym lp) lq w)

      -- This direction computes pointwise under restriction to any
      -- historical cut. Its path of normal code is definitionally constant.
      assemble : fixes p q x ≃ (left ≡ right)
      assemble = equivΠCod local ∙ₑ funExtEquiv
        ∙ₑ isoToEquiv (invIso (Σ-contractFstIso {B = line} (refl , C.nfSet _ _ refl)))
        ∙ₑ B.normal-path left right
        where
        line : fst left ≡ fst left → Type ℓ
        line l = PathP (λ i → B.Proof (L.embed (l i))) (snd left) (snd right)

    raw-exact : (p q : Track) (x : O.Raw) →
      (B.normalize (read p x) ≡ B.normalize (read q x)) ≃ fixes p q x
    raw-exact p q x = invEquiv (Compare.assemble p q x)

    exact : (p q : Track) (x : O.Raw) → (saved p x ≡ saved q x) ≃ fixes p q x
    exact p q x = compPathlEquiv (sym (Run.substitute-square p x))
      ∙ₑ compPathrEquiv (Run.substitute-square q x) ∙ₑ raw-exact p q x

    -- A freestanding normal archive may arrive without its authored source.
    -- In that case the same criterion applies to its emitted normal body and
    -- the evidence actually stored with it.
    resume : Track → O.Normal → B.Normal
    resume p = X.N.Substitution.normal-substitute (along p) A

    archive-exact : (p q : Track) (n : O.Normal) →
      (resume p n ≡ resume q n) ≃ fixes p q (O.emit n)
    archive-exact p q n = raw-exact p q (O.emit n)
