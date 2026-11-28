{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditing where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentLanguage

-- A script chooses the inspection depth independently for each arm
-- and for the binder of a request. It is ordinary finite syntax.
data Script : Type₀ where
  stop : Script
  inspect : Script → Script → Script → Script

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  open M using (Con; Body; Tm; extend; evidence; finish; choose; demand; Flag)

  data Doc {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ) :
      Script → Type (ℓ-suc ℓ) where
    hole : Doc Γ x A stop
    end : ∀ {yes no next t} → Tm G (λ g → A (x g)) t → Doc Γ x A (inspect yes no next)
    fork : ∀ {yes no next f} → Tm G (λ _ → Flag) f →
      Doc Γ x A yes → Doc Γ x A no → Doc Γ x A (inspect yes no next)
    ask : ∀ {yes no next} {q : G → X} {w : (g : G) → F (gate (x g) (q g))}
        {y : Σ G (λ g → F (q g)) → X} →
      (key : Tm G (λ _ → X) q) → Tm G (λ g → F (gate (x g) (q g))) w →
      Tm (Σ G (λ g → F (q g))) (λ _ → X) y →
      Doc (extend Γ (evidence key)) y A next → Doc Γ x A (inspect yes no next)

  Fill : ∀ {G} {Γ : Con G} {x A s} → Doc Γ x A s → Type (ℓ-suc ℓ)
  Fill {Γ = Γ} {x} {A} hole = Body Γ x A
  Fill (end _) = Unit*
  Fill (fork _ l r) = Fill l × Fill r
  Fill (ask _ _ _ k) = Fill k

  private
    arms : ∀ {j} {B : Type j} → B → B → Bool → B
    arms l r true = l
    arms l r false = r

  reclose : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → Fill d → Body Γ x A
  reclose hole t = t
  reclose (end t) _ = finish t
  reclose (fork f l r) (u , v) = choose f (arms (reclose l u) (reclose r v))
  reclose (ask q w y k) u = demand q w y (reclose k u)

  Image : ∀ {G} (Γ : Con G) (x : G → X) (A : X → Type ℓ) (s : Script) →
    Type (ℓ-suc ℓ)
  Image Γ x A s = Σ (Doc Γ x A s) Fill

  private
    join-fork : ∀ {G} {Γ : Con G} {x A yes no next b} →
      (flag : Tm G (λ _ → Flag) b) → Image Γ x A yes → Image Γ x A no →
      Image Γ x A (inspect yes no next)
    join-fork f (l , u) (r , v) = fork f l r , u , v

    join-ask : ∀ {G} {Γ : Con G} {x A yes no next q w y} →
      (key : Tm G (λ _ → X) q) → (permit : Tm G (λ g → F (gate (x g) (q g))) w) →
      (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y) →
      Image (extend Γ (evidence key)) y A next → Image Γ x A (inspect yes no next)
    join-ask q w y (k , u) = ask q w y k , u

  cut : ∀ {G} {Γ : Con G} {x A} (s : Script) → Body Γ x A → Image Γ x A s
  cut stop b = hole , b
  cut (inspect l r n) (finish t) = end t , tt*
  cut (inspect l r n) (choose f k) = join-fork f (cut l (k true)) (cut r (k false))
  cut (inspect l r n) (demand q w y k) = join-ask q w y (cut n k)

  reclose-cut : ∀ {G} {Γ : Con G} {x A} (s : Script) (b : Body Γ x A) →
    reclose (fst (cut s b)) (snd (cut s b)) ≡ b
  reclose-cut stop _ = refl
  reclose-cut (inspect l r n) (finish _) = refl
  reclose-cut (inspect l r n) (choose f k) =
    cong (choose f) (funExt (λ { true → reclose-cut l (k true) ; false → reclose-cut r (k false) }))
  reclose-cut (inspect l r n) (demand q w y k) i = demand q w y (reclose-cut n k i)

  cut-reclose : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) (u : Fill d) →
    cut s (reclose d u) ≡ (d , u)
  cut-reclose hole _ = refl
  cut-reclose (end t) tt* = refl
  cut-reclose (fork f l r) (u , v) = cong₂ (join-fork f) (cut-reclose l u) (cut-reclose r v)
  cut-reclose (ask q w y k) u = cong (join-ask q w y) (cut-reclose k u)

  decompose : ∀ {G} {Γ : Con G} {x A} (s : Script) → Body Γ x A ≃ Image Γ x A s
  decompose s = isoToEquiv (iso (cut s) (λ { (d , u) → reclose d u })
    (λ { (d , u) → cut-reclose d u }) (reclose-cut s))
