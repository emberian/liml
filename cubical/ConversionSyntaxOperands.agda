{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxOperands where

open import Cubical.Foundations.Prelude
import ConversionSyntaxRegisters

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module R = ConversionSyntaxRegisters.Over Atom Edge m

  retain-register : ∀ {Ω Θ π A f} → R.Extension Ω Θ π → R.Register Ω A f →
    R.Register Θ (λ G row → A G (π G row)) (λ G row → f G (π G row))
  retain-register R.same v = v
  retain-register (R.later extension) v = R.older (retain-register extension v)

  -- A value comes from the row, an operand instruction, or reflected
  -- evaluation. The second projection certifies it against the index.
  module At (G : R.Gnd) where
    module M = R.O.Sem G

    mutual
      env : ∀ {Ω Γ γ} (e : R.Env Ω Γ γ) (row : Ω G) →
            Σ[ ρ ∈ M.Env Γ ] ρ ≡ γ G row
      env (R.entry Γ) row = row , refl
      env (R.save e) row = env e (fst row)
      env (R.project σ e) row with env e row
      ... | ρ , p = M.env σ ρ , cong (M.env σ) p
      env (R.named e x) row with env e row | reg x row
      ... | ρ , p | w , q = (ρ , w) , (λ i → p i , q i)
      env (R.local {a = a} e v) row with env e row | reg v row
      ... | ρ , p | z , q =
        (ρ , subst (M.El a) (sym p) z) ,
        ((λ i → p i , subst-filler (M.El a) (sym p) z (~ i)) ∙ cong (p i1 ,_) q)

      reg : ∀ {Ω A f} (v : R.Register Ω A f) (row : Ω G) →
            Σ[ z ∈ A G row ] z ≡ f G row
      reg R.newest row = snd row , refl
      reg (R.older v) row = reg v (fst row)
      reg (R.from-key e k) row with env e row
      ... | ρ , p = M.val-key k ρ , cong (M.val-key k) p
      reg (R.from-term {a = a} e t) row with env e row
      ... | ρ , p = subst (M.El a) p (M.val t ρ) , fromPathP (λ i → M.val t (p i))

    -- Retaining an environment never fetches an intervening slot. The
    -- equality covers the computed environment and its certificate.
    retain-env : ∀ {Ω Θ π Γ γ} (extension : R.Extension Ω Θ π) (e : R.Env Ω Γ γ) (row : Θ G) →
      env (R.retain extension e) row ≡ env e (π G row)
    retain-env R.same e row = refl
    retain-env (R.later extension) e row = retain-env extension e (fst row)

    retain-reg : ∀ {Ω Θ π A f} (extension : R.Extension Ω Θ π) (v : R.Register Ω A f) (row : Θ G) →
      reg (retain-register extension v) row ≡ reg v (π G row)
    retain-reg R.same v row = refl
    retain-reg (R.later extension) v row = retain-reg extension v (fst row)
