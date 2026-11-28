{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredEnvironmentChart where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no; ¬_)
import AuthoredResidentSyntax as F
import AuthoredFiniteInput as I
import AuthoredResidentElaboration as E
import AuthoredResidentRegrading as G
import AuthoredResidentProgramPaths as Paths
import InternalOperationResident as Resident
import ScopedOperationSource as Lex
open Resident.Example using (module P; module M)

private
  variable n m : ℕ

tail : F.Env (suc n) → F.Env n
tail γ i = γ (F.there i)

eta : (γ : F.Env (suc n)) → F.push (γ F.here) (tail γ) ≡ γ
eta γ = funExt λ { F.here → refl ; (F.there v) → refl }

env-equality : (γ δ : F.Env n) → Dec (γ ≡ δ)
env-equality {zero} γ δ = yes (funExt λ ())
env-equality {suc n} γ δ with γ F.here ≟ δ F.here
... | no bad = no λ e → bad (cong (λ ρ → ρ F.here) e)
... | yes h with env-equality (tail γ) (tail δ)
...   | no bad = no λ e → bad (cong tail e)
...   | yes t = yes (sym (eta γ) ∙ cong₂ F.push h t ∙ eta δ)

locate : (σ : F.Subst n m) (η : F.Env n) → Dec (Σ[ δ ∈ F.Env m ] F.pull σ δ ≡ η)
locate {m = m} σ η with I.select {n = m} {P = λ δ _ → ¬ (F.pull σ δ ≡ η)} {X = λ δ _ → F.pull σ δ ≡ η}
  (λ δ _ → split (env-equality (F.pull σ δ) η))
  where
  split : ∀ {A : Type} → Dec A → (¬ A) ⊎ A
  split (no bad) = inl bad
  split (yes h) = inr h
... | inl absent = no λ { (δ , p) → absent δ false p }
... | inr (δ , _ , p) = yes (δ , p)

constant : F.Env m → F.Subst m n
constant γ i = F.lit (γ i)

private
  -- Every decision uses a written variable test in the eventual source
  -- context. Partial assignments are ordinary Boolean values.
  build : (k : ℕ) → F.Ren k n → (F.Env k → F.Producer n) → F.Producer n
  build zero vars leaf = leaf I.emptyEnv
  build (suc k) vars leaf = F.ifP (F.ref (vars F.here))
    (build k (λ v → vars (F.there v)) (λ γ → leaf (F.push true γ)))
    (build k (λ v → vars (F.there v)) (λ γ → leaf (F.push false γ)))

  run-branch : (b : F.Expr n) (t f : F.Producer n) (γ : F.Env n) (w : Bool) →
    E.dispatch-semantics (F.ifP b t f) γ w ≡ F.choose (F.read b γ) (E.dispatch-semantics t γ w) (E.dispatch-semantics f γ w)
  run-branch b t f γ w with F.read b γ
  ... | true = refl
  ... | false = refl

  choose-path : ∀ {a} {A : Type a} (b : Bool) {l r : A} {out : Bool → A} →
    l ≡ out true → r ≡ out false → F.choose b l r ≡ out b
  choose-path true l r = l
  choose-path false l r = r

  build-exact : ∀ k (vars : F.Ren k n) (leaf : F.Env k → F.Producer n) (γ : F.Env n) (w : Bool) →
    E.dispatch-semantics (build k vars leaf) γ w ≡ E.dispatch-semantics (leaf (λ i → γ (vars i))) γ w
  build-exact zero vars leaf γ w = cong (λ δ → E.dispatch-semantics (leaf δ) γ w) (funExt λ ())
  build-exact {n = n} (suc k) vars leaf γ w =
    run-branch (F.ref (vars F.here)) (bld true) (bld false) γ w ∙
    choose-path (γ (vars F.here)) {out = λ x → E.dispatch-semantics (leaf (F.push x rest)) γ w}
      (child true) (child false) ∙ cong (λ δ → E.dispatch-semantics (leaf δ) γ w) (eta (λ i → γ (vars i)))
    where
    slots : F.Ren k n
    slots = λ v → vars (F.there v)
    rest : F.Env k
    rest = λ v → γ (slots v)
    bld : Bool → F.Producer n
    bld = λ b → build k slots (λ δ → leaf (F.push b δ))
    child : (b : Bool) → E.dispatch-semantics (bld b) γ w ≡ E.dispatch-semantics (leaf (F.push b rest)) γ w
    child = λ b → build-exact k slots (λ δ → leaf (F.push b δ)) γ w

case-source : (F.Env n → F.Producer n) → F.Producer n
case-source {n} leaf = build n (λ i → i) leaf

case-source-exact : (leaf : F.Env n → F.Producer n) (γ : F.Env n) (w : Bool) →
  Lex.compile (E.Submission.source (case-source leaf) γ w) ≡ Lex.compile (E.Submission.source (leaf γ) γ w)
case-source-exact {n} leaf γ w = E.Submission.exact (case-source leaf) γ w ∙
  build-exact n (λ i → i) leaf γ w ∙ sym (E.Submission.exact (leaf γ) γ w)

-- A chart that omits an old environment can hide an actual interaction
-- front. The separator asks different *first* questions at the omitted
-- environment and asks identical questions over every reachable one.
private
  mark : Bool → F.Producer n
  mark b = F.askP (F.wire (F.lit false) (F.lit false) (F.lit b))
    (F.offer F.scalar (F.lit false) (F.lit false) (F.deliver (F.lit false) (F.lit false) (F.lit false)))

  first-tag : ∀ {w} → P.Program M.Receipt w → Bool
  first-tag (P.ret _) = false
  first-tag (P.call c _) = snd (snd c)

  mark-tag : (b : Bool) (γ : F.Env n) (w : Bool) → first-tag (Lex.compile (E.Submission.source (mark b) γ w)) ≡ b
  mark-tag b γ w = cong first-tag (E.Submission.exact (mark b) γ w)

module Coverage {n m : ℕ} (σ : F.Subst n m) where
  Covers = (η : F.Env n) → Σ[ δ ∈ F.Env m ] F.pull σ δ ≡ η
  Reflects = (p q : F.Producer n) → Paths.Paths (F.producer-sub σ p) (F.producer-sub σ q) → Paths.Paths p q

  reflect : Covers → Reflects
  reflect cover p q h η w = sym (cong (λ ρ → Lex.compile (E.Submission.source p ρ w)) here) ∙
    sym (G.submission-splice σ p δ w) ∙ h δ w ∙ G.submission-splice σ q δ w ∙
    cong (λ ρ → Lex.compile (E.Submission.source q ρ w)) here
    where
    δ = fst (cover η)
    here = snd (cover η)

  module Omitted (η : F.Env n) (absent : ¬ (Σ[ δ ∈ F.Env m ] F.pull σ δ ≡ η)) where
    flag : F.Env n → Bool
    flag ρ with env-equality ρ η
    ... | yes _ = true
    ... | no _ = false

    hit : flag η ≡ true
    hit with env-equality η η
    ... | yes _ = refl
    ... | no bad = rec (bad refl)

    miss : (δ : F.Env m) → flag (F.pull σ δ) ≡ false
    miss δ with env-equality (F.pull σ δ) η
    ... | yes p = rec (absent (δ , p))
    ... | no _ = refl

    special ordinary : F.Producer n
    special = case-source (λ ρ → mark (flag ρ))
    ordinary = mark false

    adapted : Paths.Paths (F.producer-sub σ special) (F.producer-sub σ ordinary)
    adapted δ w = G.submission-splice σ special δ w ∙
      case-source-exact (λ ρ → mark (flag ρ)) (F.pull σ δ) w ∙
      cong (λ b → Lex.compile (E.Submission.source (mark b) (F.pull σ δ) w)) (miss δ) ∙
      sym (G.submission-splice σ ordinary δ w)

    distinguished : ¬ Paths.Paths special ordinary
    distinguished h = true≢false (sym hit ∙ sym (mark-tag (flag η) η false) ∙
      cong first-tag (sym (case-source-exact (λ ρ → mark (flag ρ)) η false) ∙ h η false) ∙ mark-tag false η false)

  necessary : Reflects → Covers
  necessary r η with locate σ η
  ... | yes point = point
  ... | no absent = rec (O.distinguished (r O.special O.ordinary O.adapted))
    where module O = Omitted η absent
