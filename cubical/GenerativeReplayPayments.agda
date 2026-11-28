{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReplayPayments where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×; Σ-cong-equiv-fst; Σ-assoc-swap-≃; Σ-assoc-≃; Σ-contractFst)
open import Cubical.Data.Unit using (Unit*; tt*; isContrUnit*)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeSubstitution as Z
import GenerativeCutRealization
import GenerativeVariableWarrants
import GenerativeWarrants

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = B.D
  module C = GenerativeCutRealization.Model K T Answers
  open GenerativeVariableWarrants.Model K T Answers using (sub-paid)

  -- The new binders and their erased values are given, including any
  -- later type's dependence on the earlier ones. Their warrants are due.
  data Extension {Γ} (s : S.Tel Γ) (γ : D.Env Γ) :
      ∀ {Ξ} → S.Tel Ξ → D.Env Ξ → Type ℓ where
    same : Extension s γ s γ
    more : ∀ {Ξ a} {v : S.Tel Ξ} {ε : D.Env Ξ} → Extension s γ v ε →
      (A : S.Ty Ξ a) (x : D.Val a) → Extension s γ (S.snoc v A) (D.extend ε x)

  Due : ∀ {Γ Ξ} {s : S.Tel Γ} {v : S.Tel Ξ} {γ : D.Env Γ} {ε : D.Env Ξ} →
    Extension s γ v ε → Type ℓ
  Due same = Unit*
  Due (more {ε = ε} e A x) = Due e × B.El A ε x

  split : ∀ {Γ Ξ} {s : S.Tel Γ} {v : S.Tel Ξ} {γ : D.Env Γ} {ε : D.Env Ξ}
    (e : Extension s γ v ε) → W.WEnv v ε ≃ (W.WEnv s γ × Due e)
  split same = isoToEquiv (iso (λ η → η , tt*) fst (λ z i → fst z , snd isContrUnit* (snd z) i) (λ _ → refl))
  split {s = s} {γ = γ} (more {v = v} {ε} e A x) =
    C.Last.fields v A (D.extend ε x) ∙ₑ ≃-× (split e) (idEquiv _) ∙ₑ
    Σ-assoc-≃ {A = W.WEnv s γ} {B = λ _ → Due e} {C = λ _ _ → B.El A ε x}

  module Replay {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (δ : D.Env Δ) (η : W.WEnv u δ) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where

    Pays : W.WEnv s γ → Type ℓ
    Pays ξ = sub-paid {s = s} {u} σ fit {δ} η {γ} ξ q

    -- Choose the target receipts by carrying the supplied source receipts.
    -- With a prescribed target ξ, Pays ξ can still contain higher data.
    canonical : isContr (Σ (W.WEnv s γ) Pays)
    canonical = (env , paid) , unique
      where
      slot : ∀ {a} (v : L.Var Γ a) → isContr
        (singlP (λ i → B.sub-family σ (S.lookup s v) δ γ q (q v i) i) (W.evalW (fit v) δ η))
      slot v = isContrSinglP (λ i → B.sub-family σ (S.lookup s v) δ γ q (q v i) i)
        (W.evalW (fit v) δ η)
      env : W.WEnv s γ
      env v = fst (fst (slot v))
      paid : Pays env
      paid v = snd (fst (slot v))
      unique : (z : Σ (W.WEnv s γ) Pays) → Path (Σ (W.WEnv s γ) Pays) (env , paid) z
      unique (ξ , proof) i = (λ v → fst (snd (slot v) (ξ v , proof v) i)) ,
        (λ v → snd (snd (slot v) (ξ v , proof v) i))

    -- A host which pins its OWN destination must account for precisely
    -- the path from canonical replay to that particular attribution of
    -- warrants. In a higher reply type several such proofs can exist.
    pinned : (ξ : W.WEnv s γ) → Path (W.WEnv s γ) (fst (fst canonical)) ξ ≃ Pays ξ
    pinned = recognizeId Pays (snd (fst canonical)) canonical

    -- Older receipts and the proof that they followed this run can be
    -- reconstructed. Exactly the newly bound warrants remain to be supplied.
    growing : ∀ {Ξ} {v : S.Tel Ξ} {ε : D.Env Ξ} (e : Extension s γ v ε) →
      (Σ[ ζ ∈ W.WEnv v ε ] Pays (fst (fst (split e) ζ))) ≃ Due e
    growing {v = v} {ε} e = Σ-cong-equiv-fst {A = W.WEnv v ε} {A' = W.WEnv s γ × Due e}
      {B = λ (z : W.WEnv s γ × Due e) → Pays (fst z)} (split e)
      ∙ₑ Σ-assoc-swap-≃ {A = W.WEnv s γ} {B = λ _ → Due e} {B' = Pays}
      ∙ₑ Σ-contractFst {B = λ (_ : Σ (W.WEnv s γ) Pays) → Due e} canonical
