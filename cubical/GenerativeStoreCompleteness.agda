{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeStoreCompleteness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; _∙ₑ_; equivΠ)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeWarrantInterpretation
import GenerativePaidDictionary
import GenerativeEnvironmentStore

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries; module B; module D; module W)
  open GenerativePaidDictionary.Model K T Answers using (dictionary-reads; module C)
  open GenerativeEnvironmentStore.Model K T Answers using (store; present)

  -- The existing world/store equivalence reads exactly the authored slots.
  -- Its base environment is definitionally the same on the whole path.
  present-reads : ∀ {Γ} {s : S.Tel Γ} (V : S.Valid s) (γ : B.I.World (B.worlds s)) →
    fst (present s) γ ≡ (B.I.env (B.worlds s) γ , W.read-vars {s = s} (B.variables V) γ)
  present-reads {Γ} {s} V γ i = ρ , (cong (invEq dict) (sym (dictionary-reads V γ refl)) ∙
    retEq dict (subst (W.WEnv s) refl η) ∙ substRefl {B = W.WEnv s} η) i
    where
    ρ : D.Env Γ
    ρ = B.I.env (B.worlds s) γ
    η : W.WEnv s ρ
    η = W.read-vars {s = s} (B.variables V) γ
    dict = C.dictionary s ρ

  module At {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u}
    (V : S.Valid s) (e : t L.≈ u) (h : S.Has s A t) (k : S.Has s A u) where
    WorldProof : B.I.World (B.worlds s) → Type ℓ
    WorldProof γ = PathP (λ i → B.El A (B.I.env (B.worlds s) γ) (D.sound e (B.I.env (B.worlds s) γ) i))
      (fst (B.authored V h) γ) (fst (B.authored V k) γ)

    private
      StoredProof : B.I.World (store s) → Type ℓ
      StoredProof (δ , η) = PathP (λ i → B.El A δ (D.sound e δ i)) (W.evalW h δ η) (W.evalW k δ η)

      at-world : (γ : B.I.World (B.worlds s)) → WorldProof γ ≡ StoredProof (fst (present s) γ)
      at-world γ = (λ j → PathP (λ i → B.El A ρ (D.sound e ρ i)) (W.read-term h ν γ j) (W.read-term k ν γ j))
        ∙ sym (cong StoredProof (present-reads V γ))
        where
        ρ : D.Env Γ
        ρ = B.I.env (B.worlds s) γ
        ν : B.Variables s
        ν = B.variables V

    -- Every open receipt environment is an actual captured world up to
    -- its specified store equivalence. Thus the old representation tests
    -- the same proof space, with its full higher-dimensional information.
    complete : ((γ : B.I.World (B.worlds s)) → WorldProof γ) ≃ Carries e h k
    complete = equivΠ {B = WorldProof} {B' = StoredProof} (present s) (λ γ → pathToEquiv (at-world γ))
      ∙ₑ isoToEquiv (iso (λ f δ η → f (δ , η)) (λ f z → f (fst z) (snd z)) (λ _ → refl) (λ _ → refl))
