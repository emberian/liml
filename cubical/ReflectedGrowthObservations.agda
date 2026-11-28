{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGrowthObservations where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; _∙ₑ_; equivΠ)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; ≃-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (Π⊎≃; Σ⊎≃; ⊎-equiv)
import ReflectedEcho
import ReflectedParametricGrowth as Growth
import RelationalReachability

module Install {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Seed = Growth.Install Atom Edge
  module O = Seed.O
  module S = O.S
  module For {m} (L : O.Ground m) (Fresh : O.Ground.World L → Type m) where
    open Seed.Growth L Fresh

    module Whole {Γ x a} (c : S.Cmd Γ x a) {γ δ} (e : Core.envR Γ γ δ) where
      module K = Runs c {γ} {δ} e
      module Reach = RelationalReachability.Analysis Left.signature Right.signature Rel.bridge
        {A = λ w → Left.El a (γ , w)} {D = λ w → Right.El a (δ , w)}
        (Rel.resultR a {γ} {δ} e)

      original = Left.execute c γ
      grown = Right.execute c δ
      anew = K.Coverage.FirstUnmatched K.comparison
      rerun : Left.P.Play original → Right.P.Play grown
      rerun ρ = fst (fst (K.replay ρ))
      module Image = Reach.Image K.source K.comparison K.replay

      box : ∀ {u} (Q : Right.P.Play grown → Type u) →
        Right.P.Box grown Q ≃ (Left.P.Box original (λ ρ → Q (rerun ρ)) ×
          ((τ : Right.P.Play grown) → anew τ → Q τ))
      box Q = K.Coverage.Obligations.old-and-new K.source K.comparison Q K.replay

      diamond : ∀ {u} (Q : Right.P.Play grown → Type u) →
        Right.P.Diamond grown Q ≃ (Left.P.Diamond original (λ ρ → Q (rerun ρ)) ⊎
          (Σ[ τ ∈ Right.P.Play grown ] (anew τ × Q τ)))
      diamond Q = Reach.old-or-new K.source K.comparison Q K.replay

    -- For a resident returning its actual reply, split output observations
    -- directly. The old predicate reads the ticket after transport along
    -- the address comparison induced by these particular environments.
    module EchoOutputs {Γ} (x q : S.Key Γ) (warrant : S.Tm Γ (S.reply (S.gate x q)))
                       {γ δ} (e : Core.envR Γ γ δ) where
      module Echo = ReflectedEcho.Over.Resident Atom Edge x q warrant
      module A = Echo.At L γ
      module D = Echo.At R δ
      old-cut = Left.val-key q γ
      new-cut = Right.val-key q δ
      address : old-cut ≡ new-cut
      address = Core.KeyVal q γ δ e
      reindex : G.Ticket old-cut ≃ G.Ticket new-cut
      reindex = pathToEquiv (cong G.Ticket address)

      module For {u} (Q : Grown new-cut → Type u) where
        inherited : G.Ticket old-cut → Type u
        inherited v = Q (inl (subst G.Ticket address v))

        prior : Left.P.Play A.program → Type u
        prior ρ = inherited (Left.P.value A.program ρ)
        observed : Right.P.Play D.program → Type u
        observed τ = Q (Right.P.value D.program τ)

        box : Right.P.Box D.program observed ≃
          (Left.P.Box A.program prior × ((b : Fresh new-cut) → Q (inr b)))
        box = D.box-output Q ∙ₑ Π⊎≃ {E = Q} ∙ₑ ≃-×
          (invEquiv (A.box-output inherited ∙ₑ
            equivΠ {B = inherited} {B' = λ v → Q (inl v)} reindex (λ _ → idEquiv _)))
          (idEquiv _)

        diamond : Right.P.Diamond D.program observed ≃
          (Left.P.Diamond A.program prior ⊎ (Σ[ b ∈ Fresh new-cut ] Q (inr b)))
        diamond = D.diamond-output Q ∙ₑ Σ⊎≃ {E = Q} ∙ₑ ⊎-equiv
          (invEquiv (A.diamond-output inherited ∙ₑ
            Σ-cong-equiv-fst {B = λ v → Q (inl v)} reindex))
          (idEquiv _)
