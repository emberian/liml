{-# OPTIONS --cubical --safe --guardedness #-}
module PureSubstitutionCompletion where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
import DependentSyntax
import PureSubstitutionWords

module Completion {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureSubstitutionWords.Words X F public
  private variable G D H : Type ℓ

  -- Each administrative coercion comes with its generated object proof
  -- and a 2-cell identifying its interpretation with the constant path.
  record Silent {G : Type ℓ} {A : Fam G} {u : Section A} (a b : Tm G A u) : Type (ℓ-suc ℓ) where
    constructor traced
    field
      rule : Conv G a b
      quiet : (g : G) → sound rule g ≡ refl
  open Silent public

  private
    sid : {A : Fam G} {u : Section A} (t : Tm G A u) → Silent t t
    sid t = traced (same t) (λ _ → refl)

    sinv : {A : Fam G} {u : Section A} {t t' : Tm G A u} → Silent t t' → Silent t' t
    sinv p = traced (inverse (rule p)) (λ g → cong sym (quiet p g))

    _then_ : {A : Fam G} {u : Section A} {a b c : Tm G A u} →
             Silent a b → Silent b c → Silent a c
    p then q = traced (through (rule p) (rule q))
      (λ g → cong₂ _∙_ (quiet p g) (quiet q g) ∙ sym (rUnit refl))
    infixr 3 _then_

    erase-id : {A : Fam G} {u : Section A} (t : Tm G A u) → Silent (inst t ident) t
    erase-id t = traced (instId t) (λ _ → refl)

    fuse : {A : Fam H} {u : Section A} {s : G → H} {r : D → G}
      (t : Tm H A u) (σ : Sub G H s) (τ : Sub D G r) →
      Silent (inst (inst t σ) τ) (inst t (after σ τ))
    fuse t σ τ = traced (instComp t σ τ) (λ _ → refl)

    along : {A : Fam G} {u : Section A} {a b : Tm G A u} {s : D → G} →
      (σ : Sub D G s) → Silent a b → Silent (inst a σ) (inst b σ)
    along {s = s} σ p = traced (reindexConv σ (rule p)) (λ d → quiet p (s d))

  action : {s : D → G} {σ τ : Sub D G s} {A : Fam G} {u : Section A} →
    CatEq σ τ → (t : Tm G A u) → Silent (inst t σ) (inst t τ)
  action (eq-id σ) t = sid (inst t σ)
  action (eq-inv p) t = sinv (action p t)
  action (eq-seq p q) t = action p t then action q t
  action (id-left σ) t = sinv (fuse t ident σ) then along σ (erase-id t)
  action (id-right σ) t = sinv (fuse t σ ident) then erase-id (inst t σ)
  action (reassoc σ τ υ) t =
    sinv (fuse t (after σ τ) υ) then along υ (sinv (fuse t σ τ)) then
    fuse (inst t σ) τ υ then fuse t σ (after τ υ)
  action (congr-after {σ = σ} {σ'} {τ} {τ'} p q) t =
    sinv (fuse t σ τ) then along τ (action p t) then
    action q (inst t σ') then fuse t σ' τ'

  -- For any conversion, both routes around the reindexing square give the
  -- same path, including at families whose identity types have higher paths.
  action-natural : {s : D → G} {σ τ : Sub D G s} {A : Fam G}
    {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (c : CatEq σ τ) (e : Conv G a b) (d : D) →
    sound (through (rule (action c a)) (reindexConv τ e)) d ≡
    sound (through (reindexConv σ e) (rule (action c b))) d
  action-natural {s = s} {a = a} {b} c e d =
    let E = sound e (s d)
    in cong (_∙ E) (quiet (action c a) d) ∙ sym (lUnit E) ∙
       rUnit E ∙ cong (E ∙_) (sym (quiet (action c b) d))

  -- This critical pair is present even on a single open term. Fusing old
  -- substitutions and erasing the inner identity first yield different syntax.
  -- Both branches can now finish, and we compare the interpreted derivations.
  identity-peak : {s : D → G} {A : Fam G} {u : Section A}
    (t : Tm G A u) (σ : Sub D G s) (d : D) →
    sound (through (instComp t ident σ) (rule (action (id-left σ) t))) d ≡
    sound (reindexConv σ (instId t)) d
  identity-peak t σ d = quiet (fuse t ident σ then action (id-left σ) t) d
