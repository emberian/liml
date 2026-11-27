{-# OPTIONS --cubical --safe --guardedness #-}
module LanguageInitiality where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.HLevels using (isContrΠ; isContrΣ; isOfHLevelPathP)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentLanguage
import SourceInitiality
import PurePresentation

module Combined {ℓ p m : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X)
                (Pure : Type p) where
  private module BodyAlgebra = SourceInitiality.For X F gate

  -- Each algebra may use the entire pure interpretation, including the
  -- computation evidence it supplies for terms in the extended telescope.
  -- Quantification uses the same host-indexed result families as Body; an
  -- archived Image additionally carries its own resultTy derivation.
  module Algebra
    (D : (h : Pure) (A : X → Type ℓ) → BodyAlgebra.Motive A m)
    (op : (h : Pure) (A : X → Type ℓ) → BodyAlgebra.Operations A (D h A)) where

    module At (h : Pure) (A : X → Type ℓ) where
      open BodyAlgebra.Displayed A (D h A) (op h A) public

    Bodies : Pure → Type (ℓ-max (ℓ-suc ℓ) m)
    Bodies h = (A : X → Type ℓ) → At.Section h A

    bodies-initial : (h : Pure) → isContr (Bodies h)
    bodies-initial h = isContrΠ (At.displayed-source-initial h)

    Whole : Type (ℓ-max p (ℓ-max (ℓ-suc ℓ) m))
    Whole = Σ Pure Bodies

    joint-initial : isContr Pure → isContr Whole
    joint-initial pure-initial = isContrΣ pure-initial bodies-initial

    -- Fix both endpoint body interpretations, including their beta proofs.
    -- There is a contractible space of ways to transport one to the other
    -- along a prescribed comparison of pure interpretations.
    lift-path : ∀ {h k : Pure} (p : h ≡ k) (u : Bodies h) (v : Bodies k)
              → isContr (PathP (λ i → Bodies (p i)) u v)
    lift-path {k = k} p u v = isOfHLevelPathP 0 (bodies-initial k) u v

    -- A square in the pure base likewise lifts with its two opposite
    -- faces fixed, over the SAME square and relative to both endpoints.
    lift-square : ∀ {h k : Pure} {p q : h ≡ k}
                  (s : p ≡ q) {u : Bodies h} {v : Bodies k}
                  (up : PathP (λ i → Bodies (p i)) u v)
                  (vp : PathP (λ i → Bodies (q i)) u v)
                → isContr (PathP (λ j → PathP (λ i → Bodies (s j i)) u v) up vp)
    lift-square {q = q} s {u} {v} up vp = isOfHLevelPathP 0 (lift-path q u v) up vp

-- A mixed interpretation can visit open *pure* syntax along the exact
-- source receipt, including the projection out of each new reply binder.
-- Each entry in a reading inhabits the motive for that particular derivation.
module ReceiptReading {ℓ m : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  private module S = ResidentLanguage.Machine X F gate
  private module BodyAlgebra = SourceInitiality.For X F gate
  open S using (Con; Ty; Tm; Sub; Fam; Section; Body; Run; finish; choose; demand;
                extend; evidence; wk; meaning)

  module _ (C : ∀ {G} → Con G → Type m)
           (T : ∀ {G B} → Ty G B → Type m)
           (V : ∀ {G B z} → Tm G B z → Type m)
           (S₀ : ∀ {D G s} → Sub D G s → Type m) where

    record Binder {G : Type ℓ} {Γ : Con G} {x q : G → X}
                  {u : (g : G) → F (gate (x g) (q g))} {y : Σ G (λ g → F (q g)) → X}
                  (key : Tm G (λ _ → X) q) (permit : Tm G (λ g → F (gate (x g) (q g))) u)
                  (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y) : Type m where
      field
        context : C Γ
        name : V key
        warrant : V permit
        reply-type : T (evidence key)
        extended : C (extend Γ (evidence key))
        project : S₀ (wk {A = λ g → F (q g)})
        destination : V route

    Reading : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → Type m
    Reading (finish t) g ρ = V t
    Reading (choose flag arms) g ρ = V flag × Reading (arms (lower (meaning flag g))) g ρ
    Reading {Γ = Γ} {x = x} (demand key permit route k) g (v , ρ) =
      Binder {Γ = Γ} {x = x} key permit route × Reading k (g , v) ρ

    Read : (A : X → Type ℓ) → BodyAlgebra.Motive A (ℓ-max ℓ m)
    Read A {G} b = (g : G) (ρ : Run b g) → Reading b g ρ

    module Interpret
      (readCon : ∀ {G} (Γ : Con G) → C Γ) (readTy : ∀ {G B} (a : Ty G B) → T a)
      (readTm : ∀ {G B z} (t : Tm G B z) → V t) (readSub : ∀ {D G s} (σ : Sub D G s) → S₀ σ)
      where

      private
        at-binder : ∀ {G Γ x q u y} (key : Tm G (λ _ → X) q)
                    (permit : Tm G (λ g → F (gate (x g) (q g))) u)
                    (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y)
                    → Binder {Γ = Γ} {x = x} key permit route
        Binder.context (at-binder {Γ = Γ} key permit route) = readCon Γ
        Binder.name (at-binder key permit route) = readTm key
        Binder.warrant (at-binder key permit route) = readTm permit
        Binder.reply-type (at-binder key permit route) = readTy (evidence key)
        Binder.extended (at-binder {Γ = Γ} key permit route) = readCon (extend Γ (evidence key))
        Binder.project (at-binder {q = q} key permit route) = readSub (wk {A = λ g → F (q g)})
        Binder.destination (at-binder key permit route) = readTm route

      operations : (A : X → Type ℓ) → BodyAlgebra.Operations A (Read A)
      BodyAlgebra.Operations.at-finish (operations A) t g ρ = readTm t
      BodyAlgebra.Operations.at-choose (operations A) flag arms k g ρ =
        readTm flag , k (lower (meaning flag g)) g ρ
      BodyAlgebra.Operations.at-demand (operations A) {Γ = Γ} {x = x} key permit route k run g (v , ρ) =
        at-binder {Γ = Γ} {x = x} key permit route , run (g , v) ρ

-- Specialization to the actual four pure sorts and the three effect
-- constructors, relative to the fixed ground signature and semantic indices.
module Fixed {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module Pure = PurePresentation.Present X F
  private module BodyAlgebra = SourceInitiality.For X F gate

  module WithPure {d : Level} (D : Pure.Motive d) (step : Pure.Step D) where
    module H = Pure.Displayed D step
    private module R = ReceiptReading {m = d} X F gate

    module Joint {m : Level}
      (B : (h : H.Section) (A : X → Type ℓ) → BodyAlgebra.Motive A m)
      (op : (h : H.Section) (A : X → Type ℓ) → BodyAlgebra.Operations A (B h A)) where
      open Combined.Algebra X F gate H.Section B op public using (Whole; Bodies; lift-path; lift-square)

      language-initial : isContr Whole
      language-initial = Combined.Algebra.joint-initial X F gate H.Section B op H.sections-contractible

    private
      open Pure.L using (conS; tyS; tmS; subS)
      open Pure.L.Raw using (Con; Ty; Tm; Sub)
      C : ∀ {G} → Con G → Type d
      C {G} = D {conS G}
      T : ∀ {G B} → Ty G B → Type d
      T {G} {B} = D {tyS G B}
      V : ∀ {G B z} → Tm G B z → Type d
      V {G} {B} {z} = D {tmS G B z}
      S₀ : ∀ {D G s} → Sub D G s → Type d
      S₀ {D₀} {G} {s} = D {subS D₀ G s}

      module Inspect (h : H.Section) where
        open R.Interpret C T V S₀
          (λ {G} → H.Section.run h {conS G})
          (λ {G} {B} → H.Section.run h {tyS G B})
          (λ {G} {B} {z} → H.Section.run h {tmS G B z})
          (λ {D₀} {G} {s} → H.Section.run h {subS D₀ G s}) public

    -- Every demand reached in this instance reads all four sorts using
    -- the same pure morphism. The next frame uses the extended telescope
    -- and is selected by the reply in the supplied run.
    module Reading = Joint (λ _ A → R.Read C T V S₀ A) Inspect.operations

    reading-initial : isContr Reading.Whole
    reading-initial = Reading.language-initial

    module Denotation = Joint (λ _ A → BodyAlgebra.Evaluated A) (λ _ A → BodyAlgebra.evaluating A)

    -- Choose the existing evaluator itself for all result families. The
    -- first component of this center is the pure structural interpreter.
    denotation-initial : isContr Denotation.Whole
    denotation-initial = isContrΣ H.sections-contractible (λ _ → isContrΠ BodyAlgebra.denote-initial)

  -- The targets and operation handlers themselves may vary along an
  -- index path. Reindexing respects composition, and the compatible
  -- path of joint interpretations is unique with its boundary fixed.
  module Vary {z d m : Level} {Z : Type z}
    (D : (a : Z) → Pure.Motive d) (step : (a : Z) → Pure.Step (D a))
    (B : (a : Z) (h : Pure.Displayed.Section (D a) (step a)) (A : X → Type ℓ) → BodyAlgebra.Motive A m)
    (op : (a : Z) (h : Pure.Displayed.Section (D a) (step a)) (A : X → Type ℓ)
        → BodyAlgebra.Operations A (B a h A)) where

    module Slice (a : Z) where
      open WithPure.Joint (D a) (step a) (B a) (op a) public

    reindex-compose : {a b c : Z} (p : a ≡ b) (q : b ≡ c) (u : Slice.Whole a)
      → subst Slice.Whole (p ∙ q) u ≡ subst Slice.Whole q (subst Slice.Whole p u)
    reindex-compose = substComposite Slice.Whole

    changed-interpretations : {a b : Z} (p : a ≡ b) (u : Slice.Whole a) (v : Slice.Whole b)
      → isContr (PathP (λ i → Slice.Whole (p i)) u v)
    changed-interpretations {b = b} p u v = isOfHLevelPathP 0 (Slice.language-initial b) u v
