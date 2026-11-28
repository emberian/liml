{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv)
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as E
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as Move
import GenerativeAnnotationLaws as Law
import GenerativeMonicRegraft as Mono
import GenerativePairChart as Pair
import GenerativePairWorlds as Worlds
import GenerativeEmbedding as Emb
import GenerativeProjectionLogic as Logic
open import GenerativeRenamingReflection using (wk-injective)

private variable
  Γ Δ Θ : L.Ctx

-- Compose the payments of two authored programs as well as the raw actions.
fit-compose : (σ : Tr.Sub Γ Δ) (τ : Tr.Sub Δ Θ) (T : G.Tel Γ) (U : G.Tel Δ) (V : G.Tel Θ) →
  Move.Substitution.Fit σ T U → Move.Substitution.Fit τ U V → Move.Substitution.Fit (Law.then σ τ) T V
fit-compose σ τ T U V f g v = fst actual , E.eq-trans (snd actual) (E.eq-trans (E.sub-eq (Tr.erase τ) (snd (f v)))
  (E.eq-path (E.sub-comp (Tr.erase σ) (Tr.erase τ) F ∙ E.sub-ext
    {θ = λ x → L.substT (Tr.erase τ) (Tr.erase σ x)} {τ = Tr.erase (Law.then σ τ)}
    (λ x → sym (Tr.Erases.expr-erases τ (σ x))) F)))
  where
  F = G.lookup T v
  actual = Move.Move.expr τ U V g (σ v) (fst (f v))

module Over {Γ : L.Ctx} {a b c : L.Ty} (T : G.Tel Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b)
  (V : G.Valid T) (F : G.Form T A) (H : G.Form (G.snoc T A) B) where
  private module P = Pair.Chart {Γ} {a} {b} using (New; Old; forward; monic)
  private module Q = Pair.Chart.Over T A B using (source; target; paid)
  private module W = Pair.Chart.Over.At T A B V F H using (before; after)

  module Add (C : G.Ty P.New c) (formed : G.Form Q.target C) where
    grown = G.snoc Q.target C
    valid = G.snocV W.after formed
    private
      weaken : Tr.Sub P.New (P.New L.▻ c)
      weaken v = N.varC (L.vs v)

      weak-payment : Move.Substitution.Fit weaken Q.target grown
      weak-payment v = tt , E.eq-path (sym (Tr.as-renaming L.wk (G.lookup Q.target v)))

    route : Tr.Sub P.Old (P.New L.▻ c)
    route = Law.then P.forward weaken

    paid : Move.Substitution.Fit route Q.source grown
    paid = fit-compose P.forward weaken Q.source Q.target grown Q.paid weak-payment

    monic : Mono.Sub.Monic route
    monic = Mono.compose P.forward weaken P.monic (Mono.computes-renaming weaken L.wk (λ _ → L.eq-refl) wk-injective)

    -- No resident inhabiting C was required to recheck the old syntax.
    module Packet = Mono.Relocate.Frame route monic Q.source grown W.before valid paid

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module Realm = Emb.Model Key Ticket Answers using (module I; module D; El; worlds)

  module Add {Γ : L.Ctx} {a b c : L.Ty} (T : G.Tel Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b)
    (C : G.Ty (Γ L.▻ (a L.⊗ b)) c) where
    private module P = Worlds.Model.Over Key Ticket Answers T A B using (OldWorld; NewWorld; pack; unpack)
    private module Q = Pair.Chart.Over T A B using (target)

    Full = Realm.I.World (Realm.worlds (G.snoc Q.target C))
    Visible = P.OldWorld
    project : Full → Visible
    project x = P.unpack (fst x)

    -- For a particular preceding world, the entire additional obligation
    -- is one arity value together with its displayed evidence there.
    Payment : Visible → Type ℓ
    Payment γ = Σ[ x ∈ Realm.D.Val c ] Realm.El C (Realm.I.env (Realm.worlds Q.target) (P.pack γ)) x

    extensions : (γ : Visible) → fiber project γ ≃ Payment γ
    extensions γ = isoToEquiv (iso enter leave (λ _ → refl) (λ _ → refl)) ∙ₑ
      invEquiv (fiberProjEquiv Visible Payment γ)
      where
      enter : fiber project γ → fiber (fst {B = Payment}) γ
      enter ((h , x) , clock) = ((P.unpack h , x) , clock)

      leave : fiber (fst {B = Payment}) γ → fiber project γ
      leave ((h , x) , clock) = ((P.pack h , x) , clock)

    module Predicate = Logic.Along project Payment extensions
