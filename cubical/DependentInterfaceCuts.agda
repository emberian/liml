{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceCuts where

open import Cubical.Foundations.Prelude hiding (Sub; lift)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import DependentInterface as Interface

module Model {ℓ : Level} (Key Ticket : Type ℓ) where
  module I = Interface.Model Key Ticket
  open I
  private variable
    Γ Δ : L.Ctx
    a b : L.Ty
    Ω : Context Γ
    Ψ : Context Δ

  private
    env-path : ∀ {Γ} {g d : D.Env Γ} → (∀ {a} (v : L.Var Γ a) → g v ≡ d v) → Path (D.Env Γ) g d
    env-path h i v = h v i

  lift : (θ : Map Ω Ψ) (A : Family Ω a) → Map (extend Ω A) (extend Ψ (pull θ A))
  lift {Ω = Ω} {Ψ = Ψ} θ A = map (L.liftS (syntax-map θ))
    (λ { (δ , x , hx) → on θ δ , x , hx })
    λ { (δ , x , hx) → env-path λ
          { L.vz → refl
          ; (L.vs v) → D.rename-eval L.wk (syntax-map θ v) (D.extend (env Ψ δ) x) ∙
                        (λ i → tracks θ δ i v) } }

  -- Two ways of substituting under a dependent codomain. The key, its
  -- evidence, and the world on which the evidence depends agree together.
  section-cut : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (θ : Map Ω Ψ) (x : Typed {Ω = Ω} A) (δ : World Ψ) →
    on (compose (section {Ω = Ω} {A = A} x) θ) δ ≡
    on (compose (lift θ A) (section {Ω = Ψ} {A = pull θ A} (substitute {A = A} θ x))) δ
  section-cut {A = A} θ (t , h) δ i = on θ δ , p i , subst-filler (A (on θ δ)) p (h (on θ δ)) i
    where p = sym (value-sub θ t δ)

  section-syntax : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (θ : Map Ω Ψ) (x : Typed {Ω = Ω} A) {b}
    (v : L.Var (Γ L.▻ a) b) →
    syntax-map (compose (section {Ω = Ω} {A = A} x) θ) v ≡
    syntax-map (compose (lift θ A) (section {Ω = Ψ} {A = pull θ A} (substitute {A = A} θ x))) v
  section-syntax {A = A} θ (t , h) v = sym
    (S.under-beta-var (syntax-map θ) (L.substT (syntax-map θ) t) v ∙
     S.subst-single-var (syntax-map θ) t v)

  -- A family may inspect which proof accompanied its argument. The two
  -- instantiated families agree by using section-cut, before testing a reply.
  codomain-square : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (θ : Map Ω Ψ) (B : Family (extend Ω A) b)
    (x : Typed {Ω = Ω} A) →
    Path (Family Ψ b) (pull θ (at {Ω = Ω} {A = A} B x))
      (at {Ω = Ψ} {A = pull θ A} (pull (lift θ A) B) (substitute {A = A} θ x))
  codomain-square {A = A} θ B x i δ y = B (section-cut {A = A} θ x δ i) y

  -- A map into a comprehension has an underlying map, a written value,
  -- and evidence for its membership at the cut from which it was supplied.
  extend-map : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (θ : Map Ω Ψ) → Typed {Ω = Ψ} (pull θ A) → Map (extend Ω A) Ψ
  extend-map {Ψ = Ψ} θ (t , h) = map (L.extendS (syntax-map θ) t)
    (λ δ → on θ δ , D.eval t (env Ψ δ) , h δ)
    (λ δ → env-path λ { L.vz → refl ; (L.vs v) → λ i → tracks θ δ i v })

  base : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} → Map (extend Ω A) Ψ → Map Ω Ψ
  base q = map (λ v → syntax-map q (L.vs v)) (λ δ → fst (on q δ))
    (λ δ i v → tracks q δ i (L.vs v))

  argument : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (q : Map (extend Ω A) Ψ) → Typed {Ω = Ψ} (pull (base {A = A} q) A)
  argument {A = A} q = syntax-map q L.vz , λ δ →
    subst (A (fst (on q δ))) (sym (λ i → tracks q δ i L.vz)) (snd (snd (on q δ)))

  recover-cut : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (q : Map (extend Ω A) Ψ) (δ : World Ψ) →
    on q δ ≡ on (extend-map {A = A} (base {A = A} q) (argument {A = A} q)) δ
  recover-cut {A = A} q δ i = fst (on q δ) , p i , subst-filler (A (fst (on q δ))) p (snd (snd (on q δ))) i
    where p = sym (λ i → tracks q δ i L.vz)

  recover-syntax : ∀ {Γ Δ a} {Ω : Context Γ} {Ψ : Context Δ} {A : Family Ω a} (q : Map (extend Ω A) Ψ) {b} (v : L.Var (Γ L.▻ a) b) →
    syntax-map q v ≡ syntax-map (extend-map {A = A} (base {A = A} q) (argument {A = A} q)) v
  recover-syntax q L.vz = refl
  recover-syntax q (L.vs v) = refl

  -- The tracking square of the newest variable contracts along the same
  -- path used to recover its evidence. Old variables keep their entire
  -- tracking path. No truncation of arity values, cuts or evidence is needed.
  module Comprehension
    {Γ Δ a} (Ω : Context Γ) (Ψ : Context Δ) (A : Family Ω a) where

    Components : Type ℓ
    Components = Σ (Map Ω Ψ) λ θ → Typed {Ω = Ψ} (pull θ A)

    split : Map (extend Ω A) Ψ → Components
    split q = base {A = A} q , argument {A = A} q

    join : Components → Map (extend Ω A) Ψ
    join (θ , x) = extend-map {A = A} θ x

    private
      recover-tracks : (q : Map (extend Ω A) Ψ) (δ : World Ψ) → ∀ {c} (v : L.Var (Γ L.▻ a) c) →
        PathP (λ i → D.eval (recover-syntax {A = A} q v i) (env Ψ δ) ≡
          env (extend Ω A) (recover-cut {A = A} q δ i) v)
          (λ j → tracks q δ j v) (λ j → tracks (join (split q)) δ j v)
      recover-tracks q δ L.vz i j = tracks q δ (j ∧ ~ i) L.vz
      recover-tracks q δ (L.vs v) i j = tracks q δ j (L.vs v)

      recover : (q : Map (extend Ω A) Ψ) → q ≡ join (split q)
      recover q i .syntax-map v = recover-syntax {A = A} q v i
      recover q i .on δ = recover-cut {A = A} q δ i
      recover q i .tracks δ j v = recover-tracks q δ v i j

      recover-base : (θ : Map Ω Ψ) (x : Typed {Ω = Ψ} (pull θ A)) →
        fst (split (join (θ , x))) ≡ θ
      recover-base θ x i .syntax-map v = syntax-map θ v
      recover-base θ x i .on δ = on θ δ
      recover-base θ x i .tracks δ = tracks θ δ

      recover-components : (d : Components) → split (join d) ≡ d
      recover-components (θ , t , h) i =
        recover-base θ (t , h) i , t , λ δ → substRefl {B = A (on θ δ)} (h δ) i

    cut-equivalence : Map (extend Ω A) Ψ ≃ Components
    cut-equivalence = isoToEquiv (iso split join recover-components (λ q → sym (recover q)))
