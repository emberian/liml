{-# OPTIONS --cubical --safe --guardedness #-}
module SourceEquations where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sigma.Properties using (ΣPath≃PathΣ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (isEmbedding-inr)
import ResidentLanguage

module Laws {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate

  module _ {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ} where
    finish-conv : ∀ {u v} {t : Tm G (λ g → A (x g)) u} {t′ : Tm G _ v}
      → Conv G t t′ → (g : G)
      → denote (finish {Γ = Γ} {x = x} {A = A} t) g ≡ denote (finish {Γ = Γ} t′) g
    finish-conv e g = cong P.ret (sound e g)

    choose-conv : ∀ {u v} {f : Tm G (λ _ → Flag) u} {f′ : Tm G _ v}
      {ks ks′ : Bool → Body Γ x A}
      → Conv G f f′ → ((b : Bool) (g : G) → denote (ks b) g ≡ denote (ks′ b) g)
      → (g : G) → denote (choose f ks) g ≡ denote (choose f′ ks′) g
    choose-conv e branches g i = branches (lower (sound e g i)) g i

    -- Package the arguments of the source binder so both endpoints can
    -- have their own checked key, permit, route and extended telescope.
    record Request : Type (ℓ-suc ℓ) where
      constructor request
      field
        {nameOf} : G → X
        key : Tm G (λ _ → X) nameOf
        {warrant} : (g : G) → F (gate (x g) (nameOf g))
        permit : Tm G (λ g → F (gate (x g) (nameOf g))) warrant
        {destination} : Σ G (λ g → F (nameOf g)) → X
        route : Tm (Σ G (λ g → F (nameOf g))) (λ _ → X) destination
        clause : Body (extend Γ (evidence key)) destination A
    open Request

    asking : Request → Body Γ x A
    asking d = demand (key d) (permit d) (route d) (clause d)

    operation : (d : Request) (g : G) → P.Command (x g)
    operation d g = nameOf d g , warrant d g , (λ v → destination d (g , v))

    Branch : (z : X) → P.Command z → Type ℓ
    Branch z o = (v : P.Answer z o) → P.Program A (P.next z o v)

    continuation : (d : Request) (g : G) → Branch (x g) (operation d g)
    continuation d g v = denote (clause d) (g , v)

    -- A changed key changes the types of permits and replies. The route
    -- and continuation must describe what happens to each changing reply.
    demand-key-conv : (d d′ : Request) (e : Conv G (key d) (key d′))
      → ((g : G) → PathP (λ i → F (gate (x g) (sound e g i))) (warrant d g) (warrant d′ g))
      → (routes : (g : G) → PathP (λ i → F (sound e g i) → X)
                    (λ v → destination d (g , v)) (λ v → destination d′ (g , v)))
      → ((g : G) → PathP (λ i → (v : F (sound e g i)) → P.Program A (routes g i v))
                     (continuation d g) (continuation d′ g))
      → (g : G) → denote (asking d) g ≡ denote (asking d′) g
    demand-key-conv d d′ e permits routes tails g i =
      P.call (sound e g i , permits g i , routes g i) (tails g i)

    -- With the same key the ordinary generated conversions supply the
    -- permit and route paths. Only the tail needs a path over the route.
    demand-fixed-key : ∀ {q u u′ y y′} (key : Tm G (λ _ → X) q)
      {permit : Tm G (λ g → F (gate (x g) (q g))) u} {permit′ : Tm G _ u′}
      {route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y} {route′ : Tm _ _ y′}
      {k : Body (extend Γ (evidence key)) y A} {k′ : Body (extend Γ (evidence key)) y′ A}
      → Conv G permit permit′ → (e : Conv _ route route′)
      → ((z : Σ G (λ g → F (q g))) → PathP (λ i → P.Program A (sound e z i)) (denote k z) (denote k′ z))
      → (g : G) → denote (demand key permit route k) g ≡ denote (demand key permit′ route′ k′) g
    demand-fixed-key {q} key warrants routes tails g i =
      P.call (q g , sound warrants g i , (λ v → sound routes (g , v) i)) (λ v → tails (g , v) i)

    Boundary : (d d′ : Request) (g : G) → Type ℓ
    Boundary d d′ g = Σ[ p ∈ (operation d g ≡ operation d′ g) ]
      PathP (λ i → Branch (x g) (p i)) (continuation d g) (continuation d′ g)

    private
      module _ (z : X) where
        Node = Σ (P.Command z) (Branch z)
        Shape = A z ⊎ Node

        roll : Shape → P.Program A z
        roll (inl a) = P.ret a
        roll (inr (o , k)) = P.call o k

        unroll : P.Program A z → Shape
        unroll (P.ret a) = inl a
        unroll (P.call o k) = inr (o , k)

        roll-unroll : (p : P.Program A z) → roll (unroll p) ≡ p
        roll-unroll (P.ret a) = refl
        roll-unroll (P.call o k) = refl

        unroll-roll : (s : Shape) → unroll (roll s) ≡ s
        unroll-roll (inl a) = refl
        unroll-roll (inr (o , k)) = refl

        roll-equiv : Shape ≃ P.Program A z
        roll-equiv = isoToEquiv (iso roll unroll roll-unroll unroll-roll)

    -- This is an equivalence of *path spaces*: extracting the boundary
    -- from a path loses no higher evidence. This classifies denotational
    -- equality of two demands; the object-language pure conversion remains
    -- the generated relation Conv.
    demand-paths : (d d′ : Request) (g : G) → Boundary d d′ g ≃ (denote (asking d) g ≡ denote (asking d′) g)
    demand-paths d d′ g = compEquiv ΣPath≃PathΣ
      (compEquiv (_ , isEmbedding-inr _ _) (congEquiv (roll-equiv (x g))))

    -- Opening the command path gives exactly the four pieces needed at a
    -- changed request. Both the endpoints and the choice of each path are
    -- retained, so loops of commands can act on replies.
    Pieces : (d d′ : Request) (g : G) → Type ℓ
    Pieces d d′ g =
      Σ[ names ∈ (nameOf d g ≡ nameOf d′ g) ]
      Σ[ warrants ∈ PathP (λ i → F (gate (x g) (names i))) (warrant d g) (warrant d′ g) ]
      Σ[ routes ∈ PathP (λ i → F (names i) → X)
                    (λ v → destination d (g , v)) (λ v → destination d′ (g , v)) ]
      PathP (λ i → (v : F (names i)) → P.Program A (routes i v)) (continuation d g) (continuation d′ g)

    module _ (d d′ : Request) (g : G) where
      private
        pack : Pieces d d′ g → Boundary d d′ g
        pack (names , warrants , routes , tails) =
          (λ i → names i , warrants i , routes i) , tails

        unpack : Boundary d d′ g → Pieces d d′ g
        unpack (cmd , tails) =
          (λ i → cmd i .fst) , (λ i → cmd i .snd .fst) , (λ i → cmd i .snd .snd) , tails

      demand-components : Pieces d d′ g ≃ (denote (asking d) g ≡ denote (asking d′) g)
      demand-components = compEquiv (isoToEquiv (iso pack unpack (λ _ → refl) (λ _ → refl))) (demand-paths d d′ g)
