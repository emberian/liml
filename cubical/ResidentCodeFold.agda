{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCodeFold where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false; _or_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (nothing; just)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import DependentSyntax
import QuotedResident

-- Compile a fold of a lower syntax tree to syntax of the upper language.
-- At specialization time we supply code and constructor interpretations.
-- The resulting program still runs over an arbitrary upper environment.
module Compiler {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module Q = QuotedResident.Reflection X F gate
  open Q using (module L; module R)

  data Tag : Type (ℓ-suc ℓ) where
    pure : {s : L.Sort} → L.Shape s → Tag
    finish choose demand : Tag

  module Target (Y : Type (ℓ-suc ℓ)) (E : Y → Type (ℓ-suc ℓ)) where
    module T = DependentSyntax.Language Y E

    module Algebra {D : Type (ℓ-suc ℓ)} (B : T.Fam D) where
      Expr : Type (ℓ-suc (ℓ-suc ℓ))
      Expr = Σ[ f ∈ T.Section B ] T.Tm D B f

      -- A handler can use arbitrary resident bindings in D. The compiler
      -- emits ordinary source applications to combine children and interpret
      -- their constructor. Fixed order is significant for many algebras.
      module Fold
        (nil : Expr)
        {merge : (d : D) → B d → B d → B d}
        (cons : T.Tm D (λ d → B d → B d → B d) merge)
        {label : Tag → (d : D) → B d → B d}
        (node : (k : Tag) → T.Tm D (λ d → B d → B d) (label k)) where

        _∷ᵉ_ : Expr → Expr → Expr
        (a , t) ∷ᵉ (b , u) = _ , T.app (T.app cons t) u
        infixr 5 _∷ᵉ_

        wrap : Tag → Expr → Expr
        wrap k (a , t) = _ , T.app (node k) t

        gather : (ss : List L.Sort) → (R.P.Position ss → Expr) → Expr
        gather [] args = nil
        gather (_ ∷ ss) args = args nothing ∷ᵉ gather ss (λ i → args (just i))

        term : (s : L.Sort) → R.Code s → Expr
        term = R.fold (λ _ → Expr)
          (λ s op args → wrap (pure op) (gather (L.children op) args))

        body : ∀ {G x A} → Q.Code {G} x A → Expr
        body (Q.retᶜ t) = wrap finish (term _ t ∷ᵉ nil)
        body (Q.branchᶜ f b) =
          wrap choose (term _ f ∷ᵉ body (b true) ∷ᵉ body (b false) ∷ᵉ nil)
        body (Q.requestᶜ k w r b) =
          wrap demand (term _ k ∷ᵉ term _ w ∷ᵉ term _ r ∷ᵉ body b ∷ᵉ nil)

    -- Compile a closed contextual closure for the same query as
    -- QuotedResident.containsDemand. The query traverses every arm. Its
    -- execution needs only lambda, application, boolean case, and splice.
    module Audit where
      D = Unit* {ℓ-suc ℓ}
      Flag = T.Flag
      module A = Algebra {D} (λ _ → Flag)

      orT : T.Tm D (λ _ → Flag → Flag → Flag)
        (λ _ x y → T.caseFlag (λ _ → Flag) x (lift true) y)
      orT = T.lam T.boolT (T.lam T.boolT
        (T.ifT T.boolT (T.inst T.top T.wk) T.trueT T.top))

      interpret : Tag → Flag → Flag
      interpret (pure _) _ = lift false
      interpret finish _ = lift false
      interpret choose u = u
      interpret demand _ = lift true

      interpretT : (t : Tag) → T.Tm D (λ _ → Flag → Flag) (λ _ → interpret t)
      interpretT (pure _) = T.lam T.boolT T.falseT
      interpretT finish = T.lam T.boolT T.falseT
      interpretT choose = T.lam T.boolT T.top
      interpretT demand = T.lam T.boolT T.trueT

      module C = A.Fold (_ , T.falseT) orT interpretT

      pure-false : ∀ s (c : R.Code s) → fst (C.term s c) tt* ≡ lift false
      pure-false s (R.node _ _) = refl

      mergeFlag : Flag → Flag → Flag
      mergeFlag x y = T.caseFlag (λ _ → Flag) x (lift true) y

      merge-right : (u : Flag) → mergeFlag u (lift false) ≡ u
      merge-right (lift false) = refl
      merge-right (lift true) = refl

      merge-or : (u v : Bool) → mergeFlag (lift u) (lift v) ≡ lift (u or v)
      merge-or false v = refl
      merge-or true v = refl

      correct : ∀ {G x A} (c : Q.Code {G} x A) →
        fst (C.body c) tt* ≡ lift (Q.containsDemand c)
      correct (Q.retᶜ t) = refl
      correct (Q.requestᶜ _ _ _ _) = refl
      correct (Q.branchᶜ f b) =
        cong (λ h → mergeFlag h (mergeFlag u (mergeFlag v (lift false)))) (pure-false _ f)
        ∙ cong (mergeFlag u) (merge-right v)
        ∙ (λ i → mergeFlag (correct (b true) i) (correct (b false) i))
        ∙ merge-or _ _
        where
        u = fst (C.body (b true)) tt*
        v = fst (C.body (b false)) tt*

      image : ∀ {D′ G x A} (c : Q.Code {G} x A) →
        T.Tm D′ (λ _ → T.Closure (λ (_ : D) → Flag)) (λ _ → T.suspend (fst (C.body c)))
      image c = T.box T.empty (snd (C.body c))

      execute : ∀ {G x A} (c : Q.Code {G} x A) → T.Tm D (λ _ → Flag) (fst (C.body c))
      execute c = T.splice (image c) T.ident

      splice-correct : ∀ {G x A} (c : Q.Code {G} x A) →
        T.meaning (execute c) tt* ≡ lift (Q.containsDemand c)
      splice-correct = correct
