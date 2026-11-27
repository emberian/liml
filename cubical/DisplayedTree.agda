{-# OPTIONS --cubical --safe --guardedness #-}
module DisplayedTree where

open import Cubical.Foundations.Prelude

-- A dissection of an existing indexed syntax. Positions identify exactly
-- its recursive children, possibly at several different sorts or indices.
module Nodes {s r p : Level} (Sort : Type s) (Raw : Sort → Type r)
             (Pos : {a : Sort} → Raw a → Type p)
             (sortOf : {a : Sort} (t : Raw a) → Pos t → Sort)
             (child : {a : Sort} (t : Raw a) (k : Pos t) → Raw (sortOf t k)) where

  Motive : (d : Level) → Type (ℓ-max s (ℓ-max r (ℓ-suc d)))
  Motive d = {a : Sort} → Raw a → Type d

  Step : ∀ {d} → Motive d → Type (ℓ-max s (ℓ-max r (ℓ-max p d)))
  Step D = {a : Sort} (t : Raw a) → ((k : Pos t) → D (child t k)) → D t

  record Section {d : Level} (D : Motive d) (step : Step D)
                 : Type (ℓ-max s (ℓ-max r d)) where
    field
      run : {a : Sort} (t : Raw a) → D t
      β : {a : Sort} (t : Raw a) → run t ≡ step t (λ k → run (child t k))
  open Section

  -- This is ordinary dependent structural induction with a
  -- *propositional* computation rule. Its theorem of uniqueness below
  -- makes no demand for strict computation or proof-irrelevant targets.
  Induction : (d : Level) → Type (ℓ-max s (ℓ-max r (ℓ-max p (ℓ-suc d))))
  Induction d = (D : Motive d) (step : Step D) → Section D step

  module FromInduction {d : Level} (ind : Induction d) (D : Motive d) (step : Step D) where
    module _ (l r : Section D step) where
      Paths : Motive d
      Paths t = run l t ≡ run r t

      middle : ∀ {a} (t : Raw a) (hs : (k : Pos t) → Paths (child t k))
             → step t (λ k → run l (child t k)) ≡ step t (λ k → run r (child t k))
      middle t hs i = step t (λ k → hs k i)

      compare-step : Step Paths
      compare-step t hs = β l t ∙∙ middle t hs ∙∙ sym (β r t)

      comparison : Section Paths compare-step
      comparison = ind Paths compare-step

      -- The comparison's beta rule gives the fourth edge only up to
      -- equality. Replace that edge of the composition square; its other
      -- three edges are the two supplied laws and the recursive comparisons.
      natural : ∀ {a} (t : Raw a)
              → PathP (λ i → run comparison t i ≡ middle t (λ k → run comparison (child t k)) i)
                      (β l t) (β r t)
      natural t = subst Squares (sym (β comparison t)) filled
        where
        mid = middle t (λ k → run comparison (child t k))
        Squares : Paths t → Type d
        Squares low = PathP (λ i → low i ≡ mid i) (β l t) (β r t)
        filled : Squares (β l t ∙∙ mid ∙∙ sym (β r t))
        filled i j = doubleCompPath-filler (β l t) mid (sym (β r t)) (~ j) i

      sections-path : l ≡ r
      run (sections-path i) t = run comparison t i
      β (sections-path i) t = natural t i

    uniqueSections : isContr (Section D step)
    uniqueSections = ind D step , sections-path (ind D step)

-- The usual indexed polynomial, where the shape and positions are
-- chosen before filling the children. No raw child is part of a shape.
module Polynomial {s c p : Level} (Sort : Type s) (Shape : Sort → Type c)
                  (Position : {a : Sort} → Shape a → Type p)
                  (next : {a : Sort} (h : Shape a) → Position h → Sort) where
  data Tree (a : Sort) : Type (ℓ-max s (ℓ-max c p)) where
    node : (h : Shape a) → ((k : Position h) → Tree (next h k)) → Tree a

  pos : {a : Sort} → Tree a → Type p
  pos (node h _) = Position h

  sortOf : {a : Sort} (t : Tree a) → pos t → Sort
  sortOf (node h _) = next h

  child : {a : Sort} (t : Tree a) (k : pos t) → Tree (sortOf t k)
  child (node _ f) = f

  module N = Nodes Sort Tree pos sortOf child

  elim : ∀ {d} (D : N.Motive d) (step : N.Step D) {a} (t : Tree a) → D t
  elim D step (node h f) = step (node h f) (λ k → elim D step (f k))

  structural : ∀ {d} → N.Induction d
  N.Section.run (structural D step) = elim D step
  N.Section.β (structural D step) (node h f) = refl

  tree-initial : ∀ {d} (D : N.Motive d) (step : N.Step D) → isContr (N.Section D step)
  tree-initial D step = N.FromInduction.uniqueSections structural D step

  module Algebra {d : Level} (B : Sort → Type d)
                 (act : {a : Sort} (h : Shape a) → ((k : Position h) → B (next h k)) → B a) where
    Carrier : N.Motive d
    Carrier {a} _ = B a

    action : N.Step Carrier
    action (node h _) children = act h children

    -- The algebra receives the shape and the interpreted children. Its
    -- operation has no access to the discarded source trees.
    initial : isContr (N.Section Carrier action)
    initial = tree-initial Carrier action
