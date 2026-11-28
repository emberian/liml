{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeDisplayedFunctions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Unit.Properties using (isContrUnit*)
import GenerativeEmbedding
import GenerativeTelescope as G
import GenerativeWarrants
import PureLambdaSyntax as L

-- The evidence for the result may depend on the *whole* input, including
-- its evidence. Only the raw result must be selected using the raw input.
module Arrow {a p b q} (X : Type a) (P : X → Type p) (Y : X → Type b)
  (Q : (z : Σ X P) → Y (fst z) → Type q) where

  Input = Σ X P
  Raw = (x : X) → Y x
  Displayed = Σ[ f ∈ Raw ] ((x : X) (h : P x) → Q (x , h) (f x))
  Visible = (z : Input) → Σ (Y (fst z)) (Q z)

  realize : Displayed → Visible
  realize (f , d) (x , h) = f x , d x h

  -- A factor includes values at raw inputs whose evidence family is empty.
  -- Equality paths are retained, including loops at inhabited inputs.
  Factor : Visible → Type (ℓ-max a (ℓ-max p b))
  Factor g = Σ[ f ∈ Raw ] ((z : Input) → fst (g z) ≡ f (fst z))

  certify : Displayed → Σ Visible Factor
  certify d = realize d , fst d , λ z → refl

  recover : (g : Visible) → Factor g → Displayed
  recover g (f , h) = f , λ x e → subst (Q (x , e)) (h (x , e)) (snd (g (x , e)))

  certified-equiv : Displayed ≃ Σ Visible Factor
  certified-equiv = isoToEquiv (iso certify (λ z → recover (fst z) (snd z))
    (λ { (g , f , h) i →
      (λ z → h z (~ i) , subst-filler (Q z) (h z) (snd (g z)) (~ i)) ,
      f , (λ z j → h z (~ i ∨ j)) })
    (λ { (f , d) i → f , λ x e → substRefl {B = Q (x , e)} (d x e) i }))

  representation : (g : Visible) → fiber realize g ≃ Factor g
  representation g = Σ-cong-equiv-fst {B = λ v → fst v ≡ g} certified-equiv
                   ∙ₑ invEquiv (fiberProjEquiv Visible Factor g)

  same-raw-input : (g : Visible) → Factor g →
    (x : X) (h k : P x) → fst (g (x , h)) ≡ fst (g (x , k))
  same-raw-input g (f , factor) x h k = factor (x , h) ∙ sym (factor (x , k))

  -- If every raw input has contractible evidence, forgetting the separately
  -- recorded raw function is an equivalence, even for dependent Q.
  module ContractibleInputs (c : (x : X) → isContr (P x)) where
    canonical : (g : Visible) → Factor g
    canonical g = (λ x → fst (g (x , fst (c x)))) ,
      λ { (x , h) → cong (λ k → fst (g (x , k))) (sym (snd (c x) h)) }

    all-visible : Displayed ≃ Visible
    all-visible = isoToEquiv (iso realize (λ g → recover g (canonical g))
      (λ g i z → let p = snd (canonical g) z
                  in p (~ i) , subst-filler (Q z) p (snd (g z)) (~ i))
      (λ { (f , d) i → f , λ x e → substRefl {B = Q (x , e)} (d x e) i }))

module Generated {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module M = GenerativeEmbedding.Model Key Ticket Answers
  module W = GenerativeWarrants.Model Key Ticket Answers
  module D = M.D

  Total : ∀ {Γ a} → G.Ty Γ a → D.Env Γ → Type ℓ
  Total {a = a} A ρ = Σ (D.Val a) (M.El A ρ)

  evaluate : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} {t} →
    G.Has T A t → (ρ : D.Env Γ) → W.WEnv T ρ → Total A ρ
  evaluate {t = t} d ρ η = D.eval t ρ , W.evalW d ρ η

  -- Reading the witness field of the actual legacy derivation gives this
  -- same point in the total space, for every written generative term.
  read-authored : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} {t}
    (ok : G.Valid T) (d : G.Has T A t) (γ : M.I.World (M.worlds T)) →
    let ρ = M.I.env (M.worlds T) γ
    in Path (Total A ρ) (D.eval t ρ , fst (M.authored ok d) γ)
         (evaluate d ρ (W.read-vars (M.variables ok) γ))
  read-authored {t = t} ok d γ i = _ , W.read-term d (M.variables ok) γ i

  module Product {Γ a b} (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b) (ρ : D.Env Γ) where
    module F = Arrow (D.Val a) (M.El A ρ) (λ _ → D.Val b)
                     (λ z → M.El B (D.extend ρ (fst z)))

    -- Both sides use the original raw function and its original warrant.
    product-equiv : Total (G.pi A B) ρ ≃ Σ F.Visible F.Factor
    product-equiv = F.certified-equiv

    lambda : ∀ {T : G.Tel Γ} {t} (d : G.Form T A) (body : G.Has (G.snoc T A) B t)
      (η : W.WEnv T ρ) (z : Total A ρ) →
      F.realize (evaluate (G.lam d body) ρ η) z ≡
      evaluate body (D.extend ρ (fst z)) (W.extendW η (snd z))
    lambda d body η z = refl

    -- Application specializes the result family at the written argument.
    -- Its ordinary value is definitionally the raw application. Its evidence
    -- crosses the existing substitution path for B, exactly as in evalW.
    application : ∀ {T : G.Tel Γ} {f x} (d : G.Form (G.snoc T A) B)
      (u : G.Has T (G.pi A B) f) (v : G.Has T A x) (η : W.WEnv T ρ) →
      let result = F.realize (evaluate u ρ η) (evaluate v ρ η)
      in evaluate (G.app d u v) ρ η ≡
         (fst result , transport (sym (W.atLine B x ρ (fst result))) (snd result))
    application d u v η = refl

    sum-equiv : Total (G.sigma A B) ρ ≃ (Σ[ z ∈ Total A ρ ] Total B (D.extend ρ (fst z)))
    sum-equiv = isoToEquiv (iso
      (λ { ((x , y) , h , k) → (x , h) , y , k })
      (λ { ((x , h) , y , k) → (x , y) , h , k }) (λ _ → refl) (λ _ → refl))

  name-product : ∀ {Γ b} (B : G.Ty (Γ L.▻ L.key) b) (ρ : D.Env Γ) →
    Total (G.pi G.name B) ρ ≃ Product.F.Visible G.name B ρ
  name-product B ρ = Product.F.ContractibleInputs.all-visible G.name B ρ (λ _ → isContrUnit*)
