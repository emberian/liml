{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionWitness where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import DependentSyntax
import PureLayer

module Reify {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  private
    variable G D E : Type ℓ

  -- Tm is a family over denotations. Starting from source reflexivity,
  -- fill the square p (i ∧ j). At i = 0 it is constant; at i = 1 it
  -- traverses p. This is external reindexing of an existing derivation.
  -- A neutral host path can leave a neutral transport on the term tree.
  boundary : {A : Fam G} {u v : Section A} → Tm G A u →
             (p : (g : G) → u g ≡ v g) → Tm G (λ g → u g ≡ v g) p
  boundary {G = G} {u = u} a p =
    transport (λ i → Tm G (λ g → u g ≡ p g i) (λ g j → p g (i ∧ j))) (pathRefl a)

  -- sound recurses on every Conv rule, including betaCoe's substRefl.
  reflect : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
            (e : Conv G a b) → Tm G (λ g → u g ≡ v g) (sound e)
  reflect {a = a} e = boundary a (sound e)

  -- These two forms retain the explicit source path constructors. Their
  -- indices are definitionally the action of the composed/reindexed rule.
  reflect-through : {A : Fam G} {u v w : Section A}
                    {a : Tm G A u} {b : Tm G A v} {c : Tm G A w}
                    (e : Conv G a b) (f : Conv G b c) →
                    Tm G (λ g → u g ≡ w g) (sound (through e f))
  reflect-through e f = pathThen (reflect e) (reflect f)

  reflect-reindex : {A : Fam D} {u v : Section A} {a : Tm D A u} {b : Tm D A v}
                    {s : G → D} (σ : Sub G D s) (e : Conv D a b) →
                    Tm G (λ g → u (s g) ≡ v (s g)) (sound (reindexConv σ e))
  reflect-reindex σ e = inst (reflect e) σ

  -- A resident can use the path directly in the existing object-language
  -- coercion. The result retains the derivation's action on the fiber.
  convertDependent : {A : Fam G} {B : Fam (Σ G A)} {u v : Section A}
                     {a : Tm G A u} {b : Tm G A v} {w : (g : G) → B (g , u g)} →
                     Ty (Σ G A) B → (e : Conv G a b) → Tm G (λ g → B (g , u g)) w →
                     Tm G (λ g → B (g , v g))
                          (λ g → subst (λ x → B (g , x)) (sound e g) (w g))
  convertDependent bT e w = coe bT (reflect e) w

  -- Construct the conversion and its resident proof together when the
  -- producer controls the derivation. Each method below elaborates one
  -- constructor of Conv. In particular the structural nodes retain their
  -- observable object-language constructors even for abstract premises.
  record Derivation {G : Type ℓ} {A : Fam G} {u v : Section A}
                    (a : Tm G A u) (b : Tm G A v) : Type (ℓ-suc ℓ) where
    constructor proved
    field
      rule : Conv G a b
      program : Tm G (λ g → u g ≡ v g) (sound rule)
  open Derivation public

  module Rules (G : Type ℓ) where
    reflD : {A : Fam G} {u : Section A} (a : Tm G A u) → Derivation a a
    reflD a = proved (same a) (pathRefl a)

    inverseD : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
               Derivation a b → Derivation b a
    inverseD e = proved (inverse (rule e)) (pathSym (program e))

    thenD : {A : Fam G} {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w} →
            Derivation a b → Derivation b c → Derivation a c
    thenD e f = proved (through (rule e) (rule f)) (pathThen (program e) (program f))

    reindexD : {A : Fam D} {u v : Section A} {a : Tm D A u} {b : Tm D A v} {s : G → D} →
               (σ : Sub G D s) → Derivation a b → Derivation (inst a σ) (inst b σ)
    reindexD σ e = proved (reindexConv σ (rule e)) (inst (program e) σ)

    open import Cubical.Data.Bool.Base using (true; false)

    betaTrueD : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) →
                 Derivation (ifT motive trueT yes no) yes
    betaTrueD motive yes no = proved (betaTrue motive yes no) (pathRefl yes)

    betaFalseD : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) →
                 Derivation (ifT motive falseT yes no) no
    betaFalseD motive yes no = proved (betaFalse motive yes no) (pathRefl no)

    betaPiD : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {b : Section B}
                (aT : Ty G A) (body : Tm (Σ G A) B b) (arg : Tm G A u) →
                Derivation (app {B = B} (lam aT body) arg) (inst body (sub1 arg))
    betaPiD dom body arg = proved (betaPi dom body arg) (pathRefl (inst body (sub1 arg)))

    betaFstD : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                Derivation (first {B = B} (pair bT a b)) a
    betaFstD cod a b = proved (betaFst cod a b) (pathRefl a)

    betaSndD : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                Derivation (second {B = B} (pair bT a b)) b
    betaSndD cod a b = proved (betaSnd cod a b) (pathRefl b)

    betaBoxD : {A : Fam D} {t : Section A} {s : G → D}
                (Γ : Con D) (body : Tm D A t) (σ : Sub G D s) →
                Derivation (splice (box Γ body) σ) (inst body σ)
    betaBoxD Γ body σ = proved (betaBox Γ body σ) (pathRefl (inst body σ))

    betaCoeD : {A : Fam G} {B : Fam (Σ G A)} {a : Section A} {b : (g : G) → B (g , a g)}
                (bT : Ty (Σ G A) B) (x : Tm G A a) (v : Tm G (λ g → B (g , a g)) b) →
                Derivation (coe bT (pathRefl x) v) v
    betaCoeD {B = B} {a = a} {b = b} cod x v = proved (betaCoe cod x v)
      (transport (λ i → Tm G (λ g → computation g (~ i) ≡ b g)
                             (λ g j → computation g ((~ i) ∨ j))) (pathRefl v))
      where
      -- The left endpoint moves from the result of coercion to its input.
      computation : (g : G) → subst (λ y → B (g , y)) (refl {x = a g}) (b g) ≡ b g
      computation g = substRefl {B = λ y → B (g , y)} (b g)

    instIdD : {A : Fam G} {a : Section A} (t : Tm G A a) → Derivation (inst t ident) t
    instIdD t = proved (instId t) (pathRefl t)

    instCompD : {A : Fam E} {a : Section A} {r : D → E} {s : G → D}
                 (t : Tm E A a) (ρ : Sub D E r) (σ : Sub G D s) →
                 Derivation (inst (inst t ρ) σ) (inst t (after ρ σ))
    instCompD t ρ σ = proved (instComp t ρ σ) (pathRefl (inst t (after ρ σ)))

    instTopD : {A : Fam D} {s : G → D} {u : (g : G) → A (s g)} (σ : Sub G D s)
                (a : Tm G (λ g → A (s g)) u) → Derivation (inst (top {A = A}) (cons σ a)) a
    instTopD σ a = proved (instTop σ a) (pathRefl a)

    instLamD : {A : Fam D} {B : Fam (Σ D A)} {s : G → D} {v : Section B}
                (aT : Ty D A) (body : Tm (Σ D A) B v) (σ : Sub G D s) →
                Derivation (inst (lam aT body) σ)
                       (lam (tyInst aT σ) (inst body (liftSub {A = A} σ)))
    instLamD dom body σ = proved (instLam dom body σ) (pathRefl (inst (lam dom body) σ))

  module Observe where
    open import Cubical.Data.Bool.Base using (Bool; true; false)
    open import Cubical.Data.Bool.Properties using (true≢false)
    open import Cubical.Data.Empty.Base using (⊥)
    open PureLayer.Presentation X F using (Sort; Shape; tmS; node-inst; unroll)

    private
      reindexed? : {s : Sort} → Shape s → Bool
      reindexed? node-inst = true
      reindexed? _ = false

    -- Identity reindexing acts by exactly the same clock path, but a source
    -- inspector sees the explicit inst in the proof sent by the producer.
    identity-reindex-visible : {G : Type ℓ} {A : Fam G} {u : Section A}
                               (a : Tm G A u) →
      program (Rules.reindexD G ident (Rules.reflD G a)) ≡ program (Rules.reflD G a) → ⊥
    identity-reindex-visible {G = G} {u = u} a h =
      true≢false (cong (λ t → reindexed? (fst (unroll {s = sort} t))) h)
      where sort = tmS G (λ g → u g ≡ u g) (λ _ → refl)
