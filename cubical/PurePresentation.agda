{-# OPTIONS --cubical --safe --guardedness #-}
module PurePresentation where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt*)
import DisplayedTree
import PureLayer

-- A finite list of mutually typed premises can be queried at any of its
-- positions. Under a binder both the sort and the type of the child vary.
module Present {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module L = PureLayer.Presentation X F
  open L
  open Raw hiding (Section)

  Position : List Sort → Type₀
  Position [] = ⊥
  Position (_ ∷ ss) = Maybe (Position ss)

  entry : (ss : List Sort) → Position ss → Sort
  entry (s ∷ ss) nothing = s
  entry (s ∷ ss) (just i) = entry ss i

  lookup : ∀ {m} {R : Sort → Type m} (ss : List Sort) → Slots R ss →
           (i : Position ss) → R (entry ss i)
  lookup (s ∷ ss) (v , vs) nothing = v
  lookup {R = R} (s ∷ ss) (v , vs) (just i) = lookup {R = R} ss vs i

  positions : {s : Sort} (t : Syntax s) → Type₀
  positions {s} t = Position (children (fst (unroll {s} t)))

  sortOf : {s : Sort} (t : Syntax s) → positions {s} t → Sort
  sortOf {s} t = entry (children (fst (unroll {s} t)))

  child : {s : Sort} (t : Syntax s) (i : positions {s} t) → Syntax (sortOf {s} t i)
  child {s} t = lookup {R = Syntax} (children (fst (unroll {s} t))) (snd (unroll {s} t))

  module N = DisplayedTree.Nodes Sort Syntax positions sortOf child
  open N public using (Motive; Step)

  private
    no-args : ∀ {m} {B : ⊥ → Type m} (i : ⊥) → B i
    no-args ()

    infixr 6 _▹_
    _▹_ : ∀ {I : Type₀} {m} {B : Maybe I → Type m} →
          B nothing → ((i : I) → B (just i)) → (i : Maybe I) → B i
    (x ▹ f) nothing = x
    (x ▹ f) (just i) = f i

  -- Direct structural recursion on the original datatypes. Every right
  -- hand side applies the same method to precisely the listed premises.
  module Rec {m : Level} (D : Motive m) (step : Step D) where
    mutual
      con-ind : ∀ {G} (Γ : Con G) → D {conS G} Γ
      con-ind t@empty = step {conS _} t no-args
      con-ind t@(extend Γ a) = step {conS _} t (con-ind Γ ▹ ty-ind a ▹ no-args)

      ty-ind : ∀ {G A} (a : Ty G A) → D {tyS G A} a
      ty-ind t@name = step {tyS _ _} t no-args
      ty-ind t@boolT = step {tyS _ _} t no-args
      ty-ind t@(evidence key) = step {tyS _ _} t (tm-ind key ▹ no-args)
      ty-ind t@(piT domain codomain) = step {tyS _ _} t (ty-ind domain ▹ ty-ind codomain ▹ no-args)
      ty-ind t@(sigmaT domain codomain) = step {tyS _ _} t (ty-ind domain ▹ ty-ind codomain ▹ no-args)
      ty-ind t@(pathT a left right) = step {tyS _ _} t (ty-ind a ▹ tm-ind left ▹ tm-ind right ▹ no-args)
      ty-ind t@(codeT Δ a) = step {tyS _ _} t (con-ind Δ ▹ ty-ind a ▹ no-args)
      ty-ind t@(tyInst a σ) = step {tyS _ _} t (ty-ind a ▹ sub-ind σ ▹ no-args)

      tm-ind : ∀ {G A t} (e : Tm G A t) → D {tmS G A t} e
      tm-ind t@top = step {tmS _ _ _} t no-args
      tm-ind t@trueT = step {tmS _ _ _} t no-args
      tm-ind t@falseT = step {tmS _ _ _} t no-args
      tm-ind t@(ifT motive flag yes no) = step {tmS _ _ _} t (ty-ind motive ▹ tm-ind flag ▹ tm-ind yes ▹ tm-ind no ▹ no-args)
      tm-ind t@(lam domain body) = step {tmS _ _ _} t (ty-ind domain ▹ tm-ind body ▹ no-args)
      tm-ind t@(app fn arg) = step {tmS _ _ _} t (tm-ind fn ▹ tm-ind arg ▹ no-args)
      tm-ind t@(pair codomain left right) = step {tmS _ _ _} t (ty-ind codomain ▹ tm-ind left ▹ tm-ind right ▹ no-args)
      tm-ind t@(first p) = step {tmS _ _ _} t (tm-ind p ▹ no-args)
      tm-ind t@(second p) = step {tmS _ _ _} t (tm-ind p ▹ no-args)
      tm-ind t@(pathRefl v) = step {tmS _ _ _} t (tm-ind v ▹ no-args)
      tm-ind t@(pathSym p) = step {tmS _ _ _} t (tm-ind p ▹ no-args)
      tm-ind t@(pathThen p q) = step {tmS _ _ _} t (tm-ind p ▹ tm-ind q ▹ no-args)
      tm-ind t@(coe family path v) = step {tmS _ _ _} t (ty-ind family ▹ tm-ind path ▹ tm-ind v ▹ no-args)
      tm-ind t@(coeSquare family square v) = step {tmS _ _ _} t (ty-ind family ▹ tm-ind square ▹ tm-ind v ▹ no-args)
      tm-ind t@(box Δ body) = step {tmS _ _ _} t (con-ind Δ ▹ tm-ind body ▹ no-args)
      tm-ind t@(splice code σ) = step {tmS _ _ _} t (tm-ind code ▹ sub-ind σ ▹ no-args)
      tm-ind t@(inst body σ) = step {tmS _ _ _} t (tm-ind body ▹ sub-ind σ ▹ no-args)

      sub-ind : ∀ {G H s} (σ : Sub G H s) → D {subS G H s} σ
      sub-ind t@ident = step {subS _ _ _} t no-args
      sub-ind t@forget = step {subS _ _ _} t no-args
      sub-ind t@wk = step {subS _ _ _} t no-args
      sub-ind t@(cons σ v) = step {subS _ _ _} t (sub-ind σ ▹ tm-ind v ▹ no-args)
      sub-ind t@(after σ τ) = step {subS _ _ _} t (sub-ind σ ▹ sub-ind τ ▹ no-args)

    run : ∀ {s} (t : Syntax s) → D {s} t
    run {conS _} = con-ind
    run {tyS _ _} = ty-ind
    run {tmS _ _ _} = tm-ind
    run {subS _ _ _} = sub-ind

    computation : ∀ {s} (t : Syntax s) → run {s} t ≡ step {s} t (λ k → run (child {s} t k))
    computation {conS _} t@empty = cong (step {conS _} t) (funExt (λ ()))
    computation {conS _} t@(extend Γ a) = cong (step {conS _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tyS _ _} t@name = cong (step {tyS _ _} t) (funExt (λ ()))
    computation {tyS _ _} t@boolT = cong (step {tyS _ _} t) (funExt (λ ()))
    computation {tyS _ _} t@(evidence key) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just ()) }))
    computation {tyS _ _} t@(piT domain codomain) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tyS _ _} t@(sigmaT domain codomain) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tyS _ _} t@(pathT a left right) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just nothing)) → refl ; (just (just (just ()))) }))
    computation {tyS _ _} t@(codeT Δ a) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tyS _ _} t@(tyInst a σ) = cong (step {tyS _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@top = cong (step {tmS _ _ _} t) (funExt (λ ()))
    computation {tmS _ _ _} t@trueT = cong (step {tmS _ _ _} t) (funExt (λ ()))
    computation {tmS _ _ _} t@falseT = cong (step {tmS _ _ _} t) (funExt (λ ()))
    computation {tmS _ _ _} t@(ifT motive flag yes no) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just nothing)) → refl ; (just (just (just nothing))) → refl ; (just (just (just (just ())))) }))
    computation {tmS _ _ _} t@(lam domain body) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@(app fn arg) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@(pair codomain left right) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just nothing)) → refl ; (just (just (just ()))) }))
    computation {tmS _ _ _} t@(first p) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just ()) }))
    computation {tmS _ _ _} t@(second p) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just ()) }))
    computation {tmS _ _ _} t@(pathRefl v) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just ()) }))
    computation {tmS _ _ _} t@(pathSym p) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just ()) }))
    computation {tmS _ _ _} t@(pathThen p q) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@(coe family path v) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just nothing)) → refl ; (just (just (just ()))) }))
    computation {tmS _ _ _} t@(coeSquare family square v) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just nothing)) → refl ; (just (just (just ()))) }))
    computation {tmS _ _ _} t@(box Δ body) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@(splice code σ) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {tmS _ _ _} t@(inst body σ) = cong (step {tmS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {subS _ _ _} t@ident = cong (step {subS _ _ _} t) (funExt (λ ()))
    computation {subS _ _ _} t@forget = cong (step {subS _ _ _} t) (funExt (λ ()))
    computation {subS _ _ _} t@wk = cong (step {subS _ _ _} t) (funExt (λ ()))
    computation {subS _ _ _} t@(cons σ v) = cong (step {subS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))
    computation {subS _ _ _} t@(after σ τ) = cong (step {subS _ _ _} t) (funExt (λ { nothing → refl ; (just nothing) → refl ; (just (just ())) }))

  induction : ∀ {m} → N.Induction m
  N.Section.run (induction D step) = Rec.run D step
  N.Section.β (induction D step) = Rec.computation D step

  module Displayed {m : Level} (D : Motive m) (op : Step D) where
    Section = N.Section D op
    module Section = N.Section

    sections-contractible : isContr Section
    sections-contractible = N.FromInduction.uniqueSections induction D op

  -- An ordinary algebra only receives a shape and previously interpreted
  -- premises. In particular it has no access to their source terms.
  tabulate : ∀ {m} {R : Sort → Type m} (ss : List Sort)
             → ((i : Position ss) → R (entry ss i)) → Slots R ss
  tabulate [] f = tt*
  tabulate {R = R} (s ∷ ss) f = f nothing , tabulate {R = R} ss (λ i → f (just i))

  mapLayer : ∀ {m n} {R : Sort → Type m} {T : Sort → Type n}
             → ({s : Sort} → R s → T s) → {s : Sort} → Layer R s → Layer T s
  mapLayer {R = R} {T} f (op , xs) =
    op , tabulate {R = T} (children op)
      (λ i → f {entry (children op) i} (lookup {R = R} (children op) xs i))

  module Algebra {m : Level} (R : Sort → Type m) (act : {s : Sort} → Layer R s → R s) where
    carrier : Motive m
    carrier {s} _ = R s

    method : Step carrier
    method {s} t results = act (op , tabulate {R = R} (children op) results)
      where op = fst (unroll {s} t)

    module Hom = Displayed carrier method

    pure-homotopy-initial : isContr Hom.Section
    pure-homotopy-initial = Hom.sections-contractible

    -- Naturality at a raw constructor layer in the usual roll form.
    -- Hom itself stores the equivalent unrolled orientation at each term.
    layer-law : (h : Hom.Section) {s : Sort} (u : Layer Syntax s)
      → Hom.Section.run h {s} (roll u)
      ≡ act (mapLayer {R = Syntax} {T = R} (Hom.Section.run h) u)
    layer-law h {s} u = Hom.Section.β h {s} (roll u) ∙
      cong (λ v → act (mapLayer {R = Syntax} {T = R} (Hom.Section.run h) v)) (unroll-roll u)
