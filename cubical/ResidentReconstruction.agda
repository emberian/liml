{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentReconstruction where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Data.Bool.Base using (Bool)
import ResidentLanguage

module Rebuild {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate

  -- A landing supplies every old variable and the route of the old cut
  -- into the live cut. The route is itself an object term in the live context.
  record Landing {G D : Type ℓ} (Γ : Con G) (x : G → X)
                                (Δ : Con D) (y : D → X) : Type (ℓ-suc ℓ) where
    constructor land
    field
      env : G → D
      supply : Sub G D env
      clock : (g : G) → y (env g) ≡ x g
      certificate : Tm G (λ g → y (env g) ≡ x g) clock
  open Landing public

  compose : ∀ {G D E Γ Δ Θ x y z} → Landing {G} {D} Γ x Δ y →
             Landing {D} {E} Δ y Θ z → Landing Γ x Θ z
  compose (land s σ p ep) (land t τ q eq) =
    land _ (after τ σ) _ (pathThen (inst eq σ) ep)

  -- Regrade the syntax itself. This uses the path selected by the resident.
  -- A noninvertible change supplies a substitution before this comparison.
  replant : ∀ {G D Γ Δ x y A} → Landing {G} {D} Γ x Δ y → Body Δ y A → Body Γ x A
  replant {Γ = Γ} {A = A} (land s σ p ep) b =
    subst (λ z → Body Γ z A) (funExt p) (specialiseBody b σ)

  slide : ∀ {G Γ A} {a b : G → X} (h : a ≡ b) (t : Body Γ a A) (g : G) →
    denote (subst (λ z → Body Γ z A) h t) g ≡ P.move (cong (λ z → z g) h) (denote t g)
  slide {Γ = Γ} {A = A} {a = a} h t g = J
    (λ b p → denote (subst (λ z → Body Γ z A) p t) g
              ≡ P.move (cong (λ z → z g) p) (denote t g))
    (cong (λ b → denote b g) (substRefl {B = λ z → Body Γ z A} t) ∙
     sym (substRefl {B = P.Program A} (denote t g))) h

  replant-sound : ∀ {G D Γ Δ x y A} (l : Landing {G} {D} Γ x Δ y) (b : Body Δ y A) (g : G) →
    denote (replant l b) g ≡ P.move (clock l g) (denote b (env l g))
  replant-sound {Γ = Γ} (land s σ p ep) b g =
    slide (funExt p) (specialiseBody {Δ = Γ} b σ) g ∙
    cong (P.move (p g)) (specialise-sound {Δ = Γ} b σ g)

  two-landings : ∀ {G D E Γ Δ Θ x y z A} (l : Landing {G} {D} Γ x Δ y)
    (m : Landing {D} {E} Δ y Θ z) (b : Body Θ z A) (g : G) →
    denote (replant (compose l m) b) g ≡ denote (replant l (replant m b)) g
  two-landings l m b g = replant-sound (compose l m) b g ∙
    P.move-compose (clock m (env l g)) (clock l g) (denote b (env m (env l g))) ∙
    cong (P.move (clock l g)) (sym (replant-sound m b (env l g))) ∙
    sym (replant-sound l (replant m b) g)

  -- A repair is an ordinary program of the language. At every return it
  -- must furnish an actual telescope substitution and a typed clock path.
  -- Failed searches can remain parked at a demand with an empty reply fiber.
  Repairs : ∀ {G Γ x A D} → (Δ : Con D) (y : D → X) → Body {G} Γ x A → Type (ℓ-suc ℓ)
  Repairs {Γ = Γ} {x = x} Δ y (finish _) = Landing Γ x Δ y
  Repairs Δ y (choose flag arms) = (v : Bool) → Repairs Δ y (arms v)
  Repairs Δ y (demand key permit route k) = Repairs Δ y k

  install : ∀ {G Γ x A D Δ y B} (repair : Body {G} Γ x A) → Repairs {D = D} Δ y repair →
            Body Δ y B → Following B repair
  install (finish t) l saved = replant l saved
  install (choose flag arms) ls saved v = install (arms v) (ls v) saved
  install (demand key permit route k) ls saved = install k ls saved

  restore : ∀ {G Γ x A D Δ y B} (repair : Body {G} Γ x A) → Repairs {D = D} Δ y repair →
            Body Δ y B → Body Γ x B
  restore repair ls saved = graft repair (install repair ls saved)

  -- The rebuilt image exposes the actual repair run and the continuation
  -- along its own landing. This equivalence also applies to empty fibers.
  restoration-runs : ∀ {G Γ x A D Δ y B} (repair : Body {G} Γ x A)
    (ls : Repairs {D = D} Δ y repair) (saved : Body Δ y B) (g : G) →
    Run (restore repair ls saved) g ≃
    (Σ[ ρ ∈ Run repair g ] P.Play (residual repair (install repair ls saved) g ρ))
  restoration-runs repair ls saved = resume-adequacy repair (install repair ls saved)

  arrival : ∀ {G Γ x A D Δ y} (r : Body {G} Γ x A) → Repairs {D = D} Δ y r →
            (g : G) (ρ : Run r g) → Σ[ d ∈ D ] y d ≡ stop r g ρ
  arrival (finish t) l g _ = env l g , clock l g
  arrival {Δ = Δ} (choose flag arms) ls g ρ = arrival {Δ = Δ} (arms (lower (meaning flag g))) (ls (lower (meaning flag g))) g ρ
  arrival {Δ = Δ} (demand key permit route k) ls g (v , tail) = arrival {Δ = Δ} k ls (g , v) tail

  at-arrival : ∀ {G Γ x A D Δ y B} (r : Body {G} Γ x A) (ls : Repairs {D = D} Δ y r)
    (saved : Body Δ y B) (g : G) (ρ : Run r g) →
    residual r (install r ls saved) g ρ ≡ P.move (snd (arrival {Δ = Δ} r ls g ρ)) (denote saved (fst (arrival {Δ = Δ} r ls g ρ)))
  at-arrival (finish t) l saved g _ = replant-sound l saved g
  at-arrival {Δ = Δ} (choose flag arms) ls saved g ρ =
    at-arrival {Δ = Δ} (arms (lower (meaning flag g))) (ls (lower (meaning flag g))) saved g ρ
  at-arrival {Δ = Δ} (demand key permit route k) ls saved g (v , tail) = at-arrival {Δ = Δ} k ls saved (g , v) tail

  -- A second repair can itself be installed by the first. Its landing
  -- certificate is reindexed under each new reply and under the clock path.
  specialise-repairs : ∀ {D G E} {Γ : Con G} {Δ : Con D} {Θ : Con E} {x A z} {s : D → G}
    (t : Body Γ x A) (σ : Sub D G s) → Repairs Θ z t → Repairs Θ z (specialiseBody {Δ = Δ} t σ)
  specialise-repairs (finish t) σ (land u τ p ep) = land _ (after τ σ) _ (inst ep σ)
  specialise-repairs {Θ = Θ} (choose f arms) σ rs v = specialise-repairs {Θ = Θ} (arms v) σ (rs v)
  specialise-repairs {Θ = Θ} (demand q a y k) σ r = specialise-repairs {Θ = Θ} k (liftSub σ) r

  replant-repairs : ∀ {G D E Γ Δ Θ x y z A}
    (l : Landing {G} {D} Γ x Δ y) (b : Body Δ y A) →
    Repairs {D = E} Θ z b → Repairs Θ z (replant l b)
  replant-repairs {Γ = Γ} {Θ = Θ} {z = z} {A = A} (land s σ p ep) b r =
    transport (λ i → Repairs Θ z (transport-filler (λ j → Body Γ (funExt p j) A)
                                                  (specialiseBody {Δ = Γ} b σ) i))
              (specialise-repairs {Δ = Γ} {Θ = Θ} b σ r)

  chain : ∀ {G D E Γ Δ Θ x y z A B} (r : Body {G} Γ x A) (l : Repairs {D = D} Δ y r)
    (t : Body Δ y B) → Repairs {D = E} Θ z t → Repairs Θ z (restore r l t)
  chain {Θ = Θ} (finish _) l t m = replant-repairs {Θ = Θ} l t m
  chain {Θ = Θ} (choose f arms) ls t m v = chain {Θ = Θ} (arms v) (ls v) t m
  chain {Θ = Θ} (demand q a y k) ls t m = chain {Θ = Θ} k ls t m

  -- A clock comparison is data at a living cut. A comparison of two
  -- comparisons acts on the reconstructed syntax before it is interpreted.
  module HigherLanding {G D : Type ℓ} {Γ : Con G} {Δ : Con D} {x : G → X} {y : D → X}
                       {s : G → D} (σ : Sub G D s) {A : X → Type ℓ} (saved : Body Δ y A)
                       {p q : (g : G) → y (s g) ≡ x g}
                       (ep : Tm G (λ g → y (s g) ≡ x g) p)
                       (eq : Tm G (λ g → y (s g) ≡ x g) q) where
    left right : Body Γ x A
    left = replant (land s σ p ep) saved
    right = replant (land s σ q eq) saved

    act : ((g : G) → p g ≡ q g) → left ≡ right
    act h i = subst (λ z → Body Γ z A) (λ j g → h g i j) (specialiseBody saved σ)

    square : ∀ {h} → Tm G (λ g → p g ≡ q g) h → left ≡ right
    square h = act (meaning h)

    cube : ∀ {h k} (eh : Tm G (λ g → p g ≡ q g) h) (ek : Tm G (λ g → p g ≡ q g) k)
           {H : (g : G) → h g ≡ k g} → Tm G (λ g → h g ≡ k g) H → square eh ≡ square ek
    cube eh ek H i = act (λ g → meaning H g i)

    carry-run : ∀ {h} (eh : Tm G (λ g → p g ≡ q g) h) (g : G) → Run left g → Run right g
    carry-run eh g = subst (λ b → Run b g) (square eh)

    carry-return : ∀ {h} (eh : Tm G (λ g → p g ≡ q g) h) (g : G) (ρ : Run left g) →
      let b = square eh
          ρ′ = transport-filler (λ i → Run (b i) g) ρ
      in PathP (λ i → A (stop (b i) g (ρ′ i))) (result left g ρ) (result right g (carry-run eh g ρ))
    carry-return eh g ρ i =
      result (square eh i) g (transport-filler (λ j → Run (square eh j) g) ρ i)
