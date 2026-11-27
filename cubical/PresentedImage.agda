{-# OPTIONS --cubical --safe --guardedness #-}
module PresentedImage where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentLanguage
import TwoPort as Port

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate

  -- The generators live at a fixed telescope, source cut and result
  -- family. Leaves can still contain arbitrary well-typed resident demands.
  module Scope {G : Type ℓ} (Γ : M.Con G) (x : G → X) (A : X → Type ℓ) where
    Raw = M.Body Γ x A
    arms : Raw → Raw → Bool → Raw
    arms a b true = a
    arms a b false = b

    Guard : (G → M.Flag) → Type (ℓ-suc ℓ)
    Guard = M.Tm G (λ _ → M.Flag)

    branch : ∀ {v} → Guard v → Raw → Raw → Raw
    branch c a b = M.choose c (arms a b)

    -- Witnesses retain the site at which a single reduction took place.
    -- There is no constructor for an arbitrary denotational equation.
    data Step : Raw → Raw → Type (ℓ-suc ℓ) where
      β-true : (a b : Raw) → Step (branch M.trueT a b) a
      β-false : (a b : Raw) → Step (branch M.falseT a b) b
      left : ∀ {v a a'} (c : Guard v) → Step a a' → (b : Raw)
           → Step (branch c a b) (branch c a' b)
      right : ∀ {v b b'} (c : Guard v) (a : Raw) → Step b b'
            → Step (branch c a b) (branch c a b')

    -- A square, with the two orders on its boundary, is part of the
    -- presentation. No constructor truncates paths or fills other boundaries.
    data Form : Type (ℓ-suc ℓ) where
      node : Raw → Form
      edge : ∀ {a b} → Step a b → node a ≡ node b
      independent : ∀ {v a a' b b'} (c : Guard v) (s : Step a a') (t : Step b b')
        → Square (edge (right c a t)) (edge (right c a' t))
                 (edge (left c s b)) (edge (left c s b'))

    critical-routes : ∀ {v a a' b b'} (c : Guard v) (s : Step a a') (t : Step b b')
      → edge (left c s b) ∙ edge (right c a' t) ≡ edge (right c a t) ∙ edge (left c s b')
    critical-routes c s t = Square→compPath (independent c s t)

    -- Complete dependent elimination data, including the prescribed
    -- square over the square. This works for arbitrary space-valued motives.
    record Methods {u : Level} (Y : Form → Type u) : Type (ℓ-max (ℓ-suc ℓ) u) where
      field
        point : (a : Raw) → Y (node a)
        stepPath : ∀ {a b} (s : Step a b)
                → PathP (λ i → Y (edge s i)) (point a) (point b)
        exchange : ∀ {v a a' b b'} (c : Guard v) (s : Step a a') (t : Step b b')
          → SquareP (λ i j → Y (independent c s t i j))
                    (stepPath (right c a t)) (stepPath (right c a' t))
                    (stepPath (left c s b)) (stepPath (left c s b'))
    open Methods

    eliminate : ∀ {u} {Y : Form → Type u} → Methods Y → (z : Form) → Y z
    eliminate m (node a) = point m a
    eliminate m (edge s i) = stepPath m s i
    eliminate m (independent c s t i j) = exchange m c s t i j

    inspect : ∀ {u} {Y : Form → Type u} → ((z : Form) → Y z) → Methods Y
    point (inspect f) a = f (node a)
    stepPath (inspect f) s i = f (edge s i)
    exchange (inspect f) c s t i j = f (independent c s t i j)

    eliminate-inspect : ∀ {u} {Y : Form → Type u} (f : (z : Form) → Y z)
                      → eliminate (inspect f) ≡ f
    eliminate-inspect f k (node a) = f (node a)
    eliminate-inspect f k (edge s i) = f (edge s i)
    eliminate-inspect f k (independent c s t i j) = f (independent c s t i j)

    sections : ∀ {u} (Y : Form → Type u) → ((z : Form) → Y z) ≃ Methods Y
    sections Y = isoToEquiv (iso inspect eliminate (λ _ → refl) eliminate-inspect)

    -- The ordinary VM observes only the selected arm at each environment.
    -- Evaluating every single reduction supplies a path of protocol programs.
    step-sound : ∀ {a b} (s : Step a b) (g : G) → M.denote a g ≡ M.denote b g
    step-sound (β-true _ _) _ = refl
    step-sound (β-false _ _) _ = refl
    step-sound (left c s b) g with lower (M.meaning c g)
    ... | true = step-sound s g
    ... | false = refl
    step-sound (right c a t) g with lower (M.meaning c g)
    ... | true = refl
    ... | false = step-sound t g

    step-square : ∀ {v a a' b b'} (c : Guard v) (s : Step a a') (t : Step b b') (g : G)
                → Square (step-sound (right c a t) g) (step-sound (right c a' t) g)
                         (step-sound (left c s b) g) (step-sound (left c s b') g)
    step-square c s t g with lower (M.meaning c g)
    ... | true = λ i j → step-sound s g i
    ... | false = λ i j → step-sound t g j

    ProtocolAt = (g : G) → M.P.Program A (x g)
    vmMethods : Methods (λ _ → ProtocolAt)
    point vmMethods = M.denote
    stepPath vmMethods s i g = step-sound s g i
    exchange vmMethods c s t i j g = step-square c s t g i j

    execute : Form → ProtocolAt
    execute = eliminate vmMethods

    execute-square : ∀ {v a a' b b'} (c : Guard v) (s : Step a a') (t : Step b b') (g : G)
      → (λ i j → execute (independent c s t i j) g) ≡ step-square c s t g
    execute-square c s t g = refl

    -- A proof-relevant interpretation distinguishes the two boundary
    -- directions. One rewrite scheme flips precisely the first anonymous
    -- pair and one flips the second. Its square computes both coordinates.
    TwoClocks = Port.TwoPort × Port.TwoPort
    origin : TwoClocks
    origin = Port.standard , Port.standard

    clock-edge : ∀ {a b} → Step a b → origin ≡ origin
    clock-edge (β-true _ _) = refl
    clock-edge (β-false _ _) = refl
    clock-edge (left _ _ _) i = Port.swap i , Port.standard
    clock-edge (right _ _ _) i = Port.standard , Port.swap i

    clockMethods : Methods (λ _ → TwoClocks)
    point clockMethods _ = origin
    stepPath clockMethods = clock-edge
    exchange clockMethods c s t i j = Port.swap i , Port.swap j

    clocks : Form → TwoClocks
    clocks = eliminate clockMethods

    first-port-β : ∀ {v a a' b} (c : Guard v) (s : Step a a')
      → subst (λ z → Port.Address (fst (clocks z))) (edge (left c s b)) false ≡ true
    first-port-β _ _ = Port.port₀

    second-port-β : ∀ {v a b b'} (c : Guard v) (t : Step b b')
      → subst (λ z → Port.Address (snd (clocks z))) (edge (right c a t)) false ≡ true
    second-port-β _ _ = Port.port₀

  -- Passing from an actual screenshot to its point preserves its entire
  -- denotation, including all of its outstanding requests and continuations.
  present : ∀ {G} {Γ : M.Con G} {A} (img : M.Image Γ A) → Scope.Form Γ (M.cut img) A
  present img = Scope.node (M.body img)

  run-image-β : ∀ {G} {Γ : M.Con G} {A} (img : M.Image Γ A)
    → Scope.execute Γ (M.cut img) A (present img) ≡ M.denote (M.body img)
  run-image-β img = refl
