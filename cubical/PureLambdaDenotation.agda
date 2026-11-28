{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaDenotation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→; isSet×; isSetImplicitΠ)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaSoundness as N

-- The two carriers can be chosen independently, and may be empty.
module Model {ℓ : Level} (Key Ticket : Type ℓ) where
  Val : L.Ty → Type ℓ
  Val L.key = Key
  Val L.ticket = Ticket
  Val (A L.⊗ B) = Val A × Val B
  Val (A L.⇒ B) = Val A → Val B

  val-set : isSet Key → isSet Ticket → (A : L.Ty) → isSet (Val A)
  val-set k t L.key = k
  val-set k t L.ticket = t
  val-set k t (A L.⊗ B) = isSet× (val-set k t A) (val-set k t B)
  val-set k t (A L.⇒ B) = isSet→ (val-set k t B)

  Env : L.Ctx → Type ℓ
  Env Γ = ∀ {A} → L.Var Γ A → Val A

  env-set : isSet Key → isSet Ticket → (Γ : L.Ctx) → isSet (Env Γ)
  env-set k t Γ = isSetImplicitΠ (λ A → isSet→ (val-set k t A))

  extend : ∀ {Γ A} → Env Γ → Val A → Env (Γ L.▻ A)
  extend γ x L.vz = x
  extend γ x (L.vs v) = γ v

  eval : ∀ {Γ A} → L.Term Γ A → Env Γ → Val A
  eval (L.var v) γ = γ v
  eval (L.lam b) γ x = eval b (extend γ x)
  eval (L.app f x) γ = eval f γ (eval x γ)
  eval (L.pairT u v) γ = eval u γ , eval v γ
  eval (L.firstT p) γ = fst (eval p γ)
  eval (L.secondT p) γ = snd (eval p γ)

  renEnv : ∀ {Γ Δ} → L.Ren Γ Δ → Env Δ → Env Γ
  renEnv r δ v = δ (r v)

  subEnv : ∀ {Γ Δ} → L.Sub Γ Δ → Env Δ → Env Γ
  subEnv θ δ v = eval (θ v) δ

  private
    env-path : ∀ {Γ} {γ δ : Env Γ} →
      (∀ {A} (v : L.Var Γ A) → γ v ≡ δ v) → Path (Env Γ) γ δ
    env-path h i v = h v i

  ren-extend : ∀ {Γ Δ a b} (r : L.Ren Γ Δ) (δ : Env Δ) (x : Val a) (v : L.Var (Γ L.▻ a) b) →
    renEnv (L.liftR r) (extend δ x) v ≡ extend (renEnv r δ) x v
  ren-extend r δ x L.vz = refl
  ren-extend r δ x (L.vs v) = refl

  rename-eval : ∀ {Γ Δ A} (r : L.Ren Γ Δ) (t : L.Term Γ A) (δ : Env Δ) →
    eval (L.rename r t) δ ≡ eval t (renEnv r δ)
  rename-eval r (L.var v) δ = refl
  rename-eval r (L.lam b) δ = funExt λ x →
    rename-eval (L.liftR r) b (extend δ x) ∙
    cong (eval b) (env-path (ren-extend r δ x))
  rename-eval r (L.app f t) δ i = rename-eval r f δ i (rename-eval r t δ i)
  rename-eval r (L.pairT u v) δ i = rename-eval r u δ i , rename-eval r v δ i
  rename-eval r (L.firstT p) δ = cong fst (rename-eval r p δ)
  rename-eval r (L.secondT p) δ = cong snd (rename-eval r p δ)

  sub-extend : ∀ {Γ Δ a b} (θ : L.Sub Γ Δ) (δ : Env Δ) (x : Val a) (v : L.Var (Γ L.▻ a) b) →
    subEnv (L.liftS θ) (extend δ x) v ≡ extend (subEnv θ δ) x v
  sub-extend θ δ x L.vz = refl
  sub-extend θ δ x (L.vs v) = rename-eval L.wk (θ v) (extend δ x)

  single-extend : ∀ {Γ a b} (t : L.Term Γ a) (γ : Env Γ) (v : L.Var (Γ L.▻ a) b) →
    extend γ (eval t γ) v ≡ subEnv (L.single t) γ v
  single-extend t γ L.vz = refl
  single-extend t γ (L.vs v) = refl

  substitution : ∀ {Γ Δ A} (θ : L.Sub Γ Δ) (t : L.Term Γ A) (δ : Env Δ) →
    eval (L.substT θ t) δ ≡ eval t (subEnv θ δ)
  substitution θ (L.var v) δ = refl
  substitution θ (L.lam b) δ = funExt λ x →
    substitution (L.liftS θ) b (extend δ x) ∙
    cong (eval b) (env-path (sub-extend θ δ x))
  substitution θ (L.app f t) δ i = substitution θ f δ i (substitution θ t δ i)
  substitution θ (L.pairT u v) δ i = substitution θ u δ i , substitution θ v δ i
  substitution θ (L.firstT p) δ = cong fst (substitution θ p δ)
  substitution θ (L.secondT p) δ = cong snd (substitution θ p δ)

  sound : ∀ {Γ A} {t u : L.Term Γ A} → t L.≈ u →
    (γ : Env Γ) → eval t γ ≡ eval u γ
  sound L.eq-refl γ = refl
  sound (L.eq-sym e) γ = sym (sound e γ)
  sound (L.eq-trans e d) γ = sound e γ ∙ sound d γ
  sound (L.eq-lam e) γ = funExt λ x → sound e (extend γ x)
  sound (L.eq-app e d) γ i = sound e γ i (sound d γ i)
  sound (L.eq-beta b t) γ =
    cong (eval b) (env-path (single-extend t γ)) ∙
    sym (substitution (L.single t) b γ)
  sound (L.eq-eta f) γ = funExt λ x →
    cong (λ u → u x) (sym (rename-eval L.wk f (extend γ x)))
  sound (L.eq-pair e d) γ i = sound e γ i , sound d γ i
  sound (L.eq-first e) γ = cong fst (sound e γ)
  sound (L.eq-second e) γ = cong snd (sound e γ)
  sound (L.eq-beta-first u v) γ = refl
  sound (L.eq-beta-second u v) γ = refl
  sound (L.eq-eta-pair p) γ = refl

  normalization : ∀ {Γ A} (t : L.Term Γ A) (γ : Env Γ) →
    eval t γ ≡ eval (L.embed (L.nf t)) γ
  normalization t = sound (N.normalizes t)
