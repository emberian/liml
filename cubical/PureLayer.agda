{-# OPTIONS --cubical --safe --guardedness #-}
module PureLayer where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import DependentSyntax

-- One layer records exactly one constructor and the sorts of its immediate
-- recursive arguments. Only semantic indices occur in Shape. Every premise
-- requiring a syntax derivation is supplied through a slot of R.
module Presentation {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module Raw = DependentSyntax.Language X F
  open Raw using (Fam; Section; Flag; Closure; caseFlag; suspend; resume)

  data Sort : Type (ℓ-suc ℓ) where
    conS : Type ℓ → Sort
    tyS  : (G : Type ℓ) → Fam G → Sort
    tmS  : (G : Type ℓ) (A : Fam G) → Section A → Sort
    subS : (D G : Type ℓ) → (D → G) → Sort

  Syntax : Sort → Type (ℓ-suc ℓ)
  Syntax (conS G) = Raw.Con G
  Syntax (tyS G A) = Raw.Ty G A
  Syntax (tmS G A t) = Raw.Tm G A t
  Syntax (subS D G s) = Raw.Sub D G s

  private variable
    G D E H : Type ℓ

  data Shape : Sort → Type (ℓ-suc ℓ) where
    node-empty : Shape (conS Unit*)
    node-extend :
      {G : Type ℓ} {A : Fam G}
      → Shape (conS (Σ G A))
    node-name :
      {G : Type ℓ}
      → Shape (tyS G (λ _ → X))
    node-boolT :
      {G : Type ℓ}
      → Shape (tyS G (λ _ → Flag))
    node-evidence :
      {G : Type ℓ} {v : G → X}
      → Shape (tyS G (λ g → F (v g)))
    node-piT :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)}
      → Shape (tyS G (λ g → (x : A g) → B (g , x)))
    node-sigmaT :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)}
      → Shape (tyS G (λ g → Σ[ x ∈ A g ] B (g , x)))
    node-pathT :
      {G : Type ℓ} {A : Fam G} {u v : Section A}
      → Shape (tyS G (λ g → u g ≡ v g))
    node-codeT :
      {D G : Type ℓ} {A : Fam D}
      → Shape (tyS G (λ _ → Closure A))
    node-tyInst :
      {D G : Type ℓ} {A : Fam D} {s : G → D}
      → Shape (tyS G (λ g → A (s g)))
    node-top :
      {D : Type ℓ} {A : Fam D}
      → Shape (tmS (Σ D A) (λ z → A (fst z)) snd)
    node-trueT :
      {G : Type ℓ}
      → Shape (tmS G (λ _ → Flag) (λ _ → lift true))
    node-falseT :
      {G : Type ℓ}
      → Shape (tmS G (λ _ → Flag) (λ _ → lift false))
    node-ifT :
      {G : Type ℓ} {B : Fam (Σ G (λ _ → Flag))} {b : G → Flag} {t : (g : G) → B (g , lift
      true)} {f : (g : G) → B (g , lift false)}
      → Shape (tmS G (λ g → B (g , b g)) (λ g → caseFlag (λ bit → B (g , bit)) (b g) (t g) (f g)))
    node-lam :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {v : Section B}
      → Shape (tmS G (λ g → (x : A g) → B (g , x)) (λ g x → v (g , x)))
    node-app :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {f : (g : G) → (x : A g) → B (g , x)} {v :
      Section A}
      → Shape (tmS G (λ g → B (g , v g)) (λ g → f g (v g)))
    node-pair :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
      → Shape (tmS G (λ g → Σ[ x ∈ A g ] B (g , x)) (λ g → u g , v g))
    node-first :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {w : (g : G) → Σ[ x ∈ A g ] B (g , x)}
      → Shape (tmS G A (λ g → fst (w g)))
    node-second :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {w : (g : G) → Σ[ x ∈ A g ] B (g , x)}
      → Shape (tmS G (λ g → B (g , fst (w g))) (λ g → snd (w g)))
    node-pathRefl :
      {G : Type ℓ} {A : Fam G} {u : Section A}
      → Shape (tmS G (λ g → u g ≡ u g) (λ _ → refl))
    node-pathSym :
      {G : Type ℓ} {A : Fam G} {u v : Section A} {p : (g : G) → u g ≡ v g}
      → Shape (tmS G (λ g → v g ≡ u g) (λ g → sym (p g)))
    node-pathThen :
      {G : Type ℓ} {A : Fam G} {u v w : Section A} {p : (g : G) → u g ≡ v g} {q : (g : G) → v g
      ≡ w g}
      → Shape (tmS G (λ g → u g ≡ w g) (λ g → p g ∙ q g))
    node-coe :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {u v : Section A} {p : (g : G) → u g ≡ v g} {t
      : (g : G) → B (g , u g)}
      → Shape (tmS G (λ g → B (g , v g)) (λ g → subst (λ x → B (g , x)) (p g) (t g)))
    node-coeSquare :
      {G : Type ℓ} {A : Fam G} {B : Fam (Σ G A)} {u v : Section A} {p q : (g : G) → u g ≡ v g}
      {h : (g : G) → p g ≡ q g} {t : (g : G) → B (g , u g)}
      → Shape (tmS G (λ g → subst (λ x → B (g , x)) (p g) (t g) ≡ subst (λ x → B (g , x)) (q g) (t g)) (λ g → cong (λ r → subst (λ x → B (g , x)) r (t g)) (h g)))
    node-box :
      {D G : Type ℓ} {A : Fam D} {t : Section A}
      → Shape (tmS G (λ _ → Closure A) (λ _ → suspend t))
    node-splice :
      {D G : Type ℓ} {A : Fam D} {c : G → Closure A} {s : G → D}
      → Shape (tmS G (λ g → A (s g)) (λ g → resume (c g) (s g)))
    node-inst :
      {D G : Type ℓ} {A : Fam D} {t : Section A} {s : G → D}
      → Shape (tmS G (λ g → A (s g)) (λ g → t (s g)))
    node-ident :
      {G : Type ℓ}
      → Shape (subS G G (λ g → g))
    node-forget :
      {G : Type ℓ}
      → Shape (subS G Unit* (λ _ → tt*))
    node-wk :
      {G : Type ℓ} {A : Fam G}
      → Shape (subS (Σ G A) G fst)
    node-cons :
      {D G : Type ℓ} {A : Fam G} {s : D → G} {t : (d : D) → A (s d)}
      → Shape (subS D (Σ G A) (λ d → s d , t d))
    node-after :
      {D G H : Type ℓ} {s : G → H} {r : D → G}
      → Shape (subS D H (λ d → s (r d)))

  children : {s : Sort} → Shape s → List Sort
  children node-empty = []
  children (node-extend {G = G} {A = A}) =
    conS G ∷
    tyS G A ∷
    []
  children node-name = []
  children node-boolT = []
  children (node-evidence {G = G} {v = v}) =
    tmS G (λ _ → X) v ∷
    []
  children (node-piT {G = G} {A = A} {B = B}) =
    tyS G A ∷
    tyS (Σ G A) B ∷
    []
  children (node-sigmaT {G = G} {A = A} {B = B}) =
    tyS G A ∷
    tyS (Σ G A) B ∷
    []
  children (node-pathT {G = G} {A = A} {u = u} {v = v}) =
    tyS G A ∷
    tmS G A u ∷
    tmS G A v ∷
    []
  children (node-codeT {D = D} {A = A}) =
    conS D ∷
    tyS D A ∷
    []
  children (node-tyInst {D = D} {G = G} {A = A} {s = s}) =
    tyS D A ∷
    subS G D s ∷
    []
  children node-top = []
  children node-trueT = []
  children node-falseT = []
  children (node-ifT {G = G} {B = B} {b = b} {t = t} {f = f}) =
    tyS (Σ G (λ _ → Flag)) B ∷
    tmS G (λ _ → Flag) b ∷
    tmS G (λ g → B (g , lift true)) t ∷
    tmS G (λ g → B (g , lift false)) f ∷
    []
  children (node-lam {G = G} {A = A} {B = B} {v = v}) =
    tyS G A ∷
    tmS (Σ G A) B v ∷
    []
  children (node-app {G = G} {A = A} {B = B} {f = f} {v = v}) =
    tmS G (λ g → (x : A g) → B (g , x)) f ∷
    tmS G A v ∷
    []
  children (node-pair {G = G} {A = A} {B = B} {u = u} {v = v}) =
    tyS (Σ G A) B ∷
    tmS G A u ∷
    tmS G (λ g → B (g , u g)) v ∷
    []
  children (node-first {G = G} {A = A} {B = B} {w = w}) =
    tmS G (λ g → Σ[ x ∈ A g ] B (g , x)) w ∷
    []
  children (node-second {G = G} {A = A} {B = B} {w = w}) =
    tmS G (λ g → Σ[ x ∈ A g ] B (g , x)) w ∷
    []
  children (node-pathRefl {G = G} {A = A} {u = u}) =
    tmS G A u ∷
    []
  children (node-pathSym {G = G} {u = u} {v = v} {p = p}) =
    tmS G (λ g → u g ≡ v g) p ∷
    []
  children (node-pathThen {G = G} {u = u} {v = v} {w = w} {p = p} {q = q}) =
    tmS G (λ g → u g ≡ v g) p ∷
    tmS G (λ g → v g ≡ w g) q ∷
    []
  children (node-coe {G = G} {A = A} {B = B} {u = u} {v = v} {p = p} {t = t}) =
    tyS (Σ G A) B ∷
    tmS G (λ g → u g ≡ v g) p ∷
    tmS G (λ g → B (g , u g)) t ∷
    []
  children (node-coeSquare {G = G} {A = A} {B = B} {u = u} {p = p} {q = q} {h = h} {t = t}) =
    tyS (Σ G A) B ∷
    tmS G (λ g → p g ≡ q g) h ∷
    tmS G (λ g → B (g , u g)) t ∷
    []
  children (node-box {D = D} {A = A} {t = t}) =
    conS D ∷
    tmS D A t ∷
    []
  children (node-splice {D = D} {G = G} {A = A} {c = c} {s = s}) =
    tmS G (λ _ → Closure A) c ∷
    subS G D s ∷
    []
  children (node-inst {D = D} {G = G} {A = A} {t = t} {s = s}) =
    tmS D A t ∷
    subS G D s ∷
    []
  children node-ident = []
  children node-forget = []
  children node-wk = []
  children (node-cons {D = D} {G = G} {A = A} {s = s} {t = t}) =
    subS D G s ∷
    tmS D (λ d → A (s d)) t ∷
    []
  children (node-after {D = D} {G = G} {H = H} {s = s} {r = r}) =
    subS G H s ∷
    subS D G r ∷
    []

  Slots : ∀ {b} → (Sort → Type b) → List Sort → Type b
  Slots R [] = Unit*
  Slots R (s ∷ ss) = Σ (R s) (λ _ → Slots R ss)

  Layer : ∀ {b} → (Sort → Type b) → Sort → Type (ℓ-max (ℓ-suc ℓ) b)
  Layer R s = Σ[ op ∈ Shape s ] Slots R (children op)

  roll : {s : Sort} → Layer Syntax s → Syntax s
  roll (node-empty , tt*) = Raw.empty
  roll (node-extend {A = A} , Γ , a , tt*) = Raw.extend {A = A} Γ a
  roll (node-name , tt*) = Raw.name
  roll (node-boolT , tt*) = Raw.boolT
  roll (node-evidence {v = v} , key , tt*) = Raw.evidence {v = v} key
  roll (node-piT {A = A} {B = B} , domain , codomain , tt*) = Raw.piT {A = A} {B = B} domain codomain
  roll (node-sigmaT {A = A} {B = B} , domain , codomain , tt*) = Raw.sigmaT {A = A} {B = B} domain codomain
  roll (node-pathT {A = A} {u = u} {v = v} , ty , left , right , tt*) = Raw.pathT {A = A} {u = u} {v = v} ty left right
  roll (node-codeT {A = A} , Δ , code , tt*) = Raw.codeT {A = A} Δ code
  roll (node-tyInst {A = A} {s = s} , ty , σ , tt*) = Raw.tyInst {A = A} {s = s} ty σ
  roll (node-top {A = A} , tt*) = Raw.top {A = A}
  roll (node-trueT , tt*) = Raw.trueT
  roll (node-falseT , tt*) = Raw.falseT
  roll (node-ifT {B = B} {b = b} {t = t} {f = f} , motive , condition , yes , no , tt*) = Raw.ifT {B = B} {b = b} {t = t} {f = f} motive condition yes no
  roll (node-lam {A = A} {B = B} {v = v} , domain , body , tt*) = Raw.lam {A = A} {B = B} {v = v} domain body
  roll (node-app {A = A} {B = B} {f = f} {v = v} , fn , arg , tt*) = Raw.app {A = A} {B = B} {f = f} {v = v} fn arg
  roll (node-pair {A = A} {B = B} {u = u} {v = v} , codomain , left , right , tt*) = Raw.pair {A = A} {B = B} {u = u} {v = v} codomain left right
  roll (node-first {A = A} {B = B} {w = w} , p , tt*) = Raw.first {A = A} {B = B} {w = w} p
  roll (node-second {A = A} {B = B} {w = w} , p , tt*) = Raw.second {A = A} {B = B} {w = w} p
  roll (node-pathRefl {A = A} {u = u} , value , tt*) = Raw.pathRefl {A = A} {u = u} value
  roll (node-pathSym {A = A} {u = u} {v = v} {p = p} , proof , tt*) = Raw.pathSym {A = A} {u = u} {v = v} {p = p} proof
  roll (node-pathThen {A = A} {u = u} {v = v} {w = w} {p = p} {q = q} , left , right , tt*) = Raw.pathThen {A = A} {u = u} {v = v} {w = w} {p = p} {q = q} left right
  roll (node-coe {A = A} {B = B} {u = u} {v = v} {p = p} {t = t} , family , path , value , tt*) = Raw.coe {A = A} {B = B} {u = u} {v = v} {p = p} {t = t} family path value
  roll (node-coeSquare {A = A} {B = B} {u = u} {v = v} {p = p} {q = q} {h = h} {t = t} , family , square , value , tt*) = Raw.coeSquare {A = A} {B = B} {u = u} {v = v} {p = p} {q = q} {h = h} {t = t} family square value
  roll (node-box {A = A} {t = t} , Δ , body , tt*) = Raw.box {A = A} {t = t} Δ body
  roll (node-splice {A = A} {c = c} {s = s} , code , σ , tt*) = Raw.splice {A = A} {c = c} {s = s} code σ
  roll (node-inst {A = A} {t = t} {s = s} , body , σ , tt*) = Raw.inst {A = A} {t = t} {s = s} body σ
  roll (node-ident , tt*) = Raw.ident
  roll (node-forget , tt*) = Raw.forget
  roll (node-wk {A = A} , tt*) = Raw.wk {A = A}
  roll (node-cons {A = A} {s = s} {t = t} , σ , value , tt*) = Raw.cons {A = A} {s = s} {t = t} σ value
  roll (node-after {s = s} {r = r} , σ , τ , tt*) = Raw.after {s = s} {r = r} σ τ

  unroll : {s : Sort} → Syntax s → Layer Syntax s
  unroll {conS _} Raw.empty = node-empty , tt*
  unroll {conS _} (Raw.extend {A = A} Γ a) = node-extend {A = A} , Γ , a , tt*
  unroll {tyS _ _} Raw.name = node-name , tt*
  unroll {tyS _ _} Raw.boolT = node-boolT , tt*
  unroll {tyS _ _} (Raw.evidence {v = v} key) = node-evidence {v = v} , key , tt*
  unroll {tyS _ _} (Raw.piT {A = A} {B = B} domain codomain) = node-piT {A = A} {B = B} , domain , codomain , tt*
  unroll {tyS _ _} (Raw.sigmaT {A = A} {B = B} domain codomain) = node-sigmaT {A = A} {B = B} , domain , codomain , tt*
  unroll {tyS _ _} (Raw.pathT {A = A} {u = u} {v = v} ty left right) = node-pathT {A = A} {u = u} {v = v} , ty , left , right , tt*
  unroll {tyS _ _} (Raw.codeT {A = A} Δ code) = node-codeT {A = A} , Δ , code , tt*
  unroll {tyS _ _} (Raw.tyInst {A = A} {s = s} ty σ) = node-tyInst {A = A} {s = s} , ty , σ , tt*
  unroll {tmS _ _ _} (Raw.top {A = A}) = node-top {A = A} , tt*
  unroll {tmS _ _ _} Raw.trueT = node-trueT , tt*
  unroll {tmS _ _ _} Raw.falseT = node-falseT , tt*
  unroll {tmS _ _ _} (Raw.ifT {B = B} {b = b} {t = t} {f = f} motive condition yes no) = node-ifT {B = B} {b = b} {t = t} {f = f} , motive , condition , yes , no , tt*
  unroll {tmS _ _ _} (Raw.lam {A = A} {B = B} {v = v} domain body) = node-lam {A = A} {B = B} {v = v} , domain , body , tt*
  unroll {tmS _ _ _} (Raw.app {A = A} {B = B} {f = f} {v = v} fn arg) = node-app {A = A} {B = B} {f = f} {v = v} , fn , arg , tt*
  unroll {tmS _ _ _} (Raw.pair {A = A} {B = B} {u = u} {v = v} codomain left right) = node-pair {A = A} {B = B} {u = u} {v = v} , codomain , left , right , tt*
  unroll {tmS _ _ _} (Raw.first {A = A} {B = B} {w = w} p) = node-first {A = A} {B = B} {w = w} , p , tt*
  unroll {tmS _ _ _} (Raw.second {A = A} {B = B} {w = w} p) = node-second {A = A} {B = B} {w = w} , p , tt*
  unroll {tmS _ _ _} (Raw.pathRefl {A = A} {u = u} value) = node-pathRefl {A = A} {u = u} , value , tt*
  unroll {tmS _ _ _} (Raw.pathSym {A = A} {u = u} {v = v} {p = p} proof) = node-pathSym {A = A} {u = u} {v = v} {p = p} , proof , tt*
  unroll {tmS _ _ _} (Raw.pathThen {A = A} {u = u} {v = v} {w = w} {p = p} {q = q} left right) = node-pathThen {A = A} {u = u} {v = v} {w = w} {p = p} {q = q} , left , right , tt*
  unroll {tmS _ _ _} (Raw.coe {A = A} {B = B} {u = u} {v = v} {p = p} {t = t} family path value) = node-coe {A = A} {B = B} {u = u} {v = v} {p = p} {t = t} , family , path , value , tt*
  unroll {tmS _ _ _} (Raw.coeSquare {A = A} {B = B} {u = u} {v = v} {p = p} {q = q} {h = h} {t = t} family square value) = node-coeSquare {A = A} {B = B} {u = u} {v = v} {p = p} {q = q} {h = h} {t = t} , family , square , value , tt*
  unroll {tmS _ _ _} (Raw.box {A = A} {t = t} Δ body) = node-box {A = A} {t = t} , Δ , body , tt*
  unroll {tmS _ _ _} (Raw.splice {A = A} {c = c} {s = s} code σ) = node-splice {A = A} {c = c} {s = s} , code , σ , tt*
  unroll {tmS _ _ _} (Raw.inst {A = A} {t = t} {s = s} body σ) = node-inst {A = A} {t = t} {s = s} , body , σ , tt*
  unroll {subS _ _ _} Raw.ident = node-ident , tt*
  unroll {subS _ _ _} Raw.forget = node-forget , tt*
  unroll {subS _ _ _} (Raw.wk {A = A}) = node-wk {A = A} , tt*
  unroll {subS _ _ _} (Raw.cons {A = A} {s = s} {t = t} σ value) = node-cons {A = A} {s = s} {t = t} , σ , value , tt*
  unroll {subS _ _ _} (Raw.after {s = s} {r = r} σ τ) = node-after {s = s} {r = r} , σ , τ , tt*

  roll-unroll : {s : Sort} (t : Syntax s) → roll (unroll {s} t) ≡ t
  roll-unroll {conS _} Raw.empty = refl
  roll-unroll {conS _} (Raw.extend Γ a) = refl
  roll-unroll {tyS _ _} Raw.name = refl
  roll-unroll {tyS _ _} Raw.boolT = refl
  roll-unroll {tyS _ _} (Raw.evidence key) = refl
  roll-unroll {tyS _ _} (Raw.piT domain codomain) = refl
  roll-unroll {tyS _ _} (Raw.sigmaT domain codomain) = refl
  roll-unroll {tyS _ _} (Raw.pathT ty left right) = refl
  roll-unroll {tyS _ _} (Raw.codeT Δ code) = refl
  roll-unroll {tyS _ _} (Raw.tyInst ty σ) = refl
  roll-unroll {tmS _ _ _} Raw.top = refl
  roll-unroll {tmS _ _ _} Raw.trueT = refl
  roll-unroll {tmS _ _ _} Raw.falseT = refl
  roll-unroll {tmS _ _ _} (Raw.ifT motive condition yes no) = refl
  roll-unroll {tmS _ _ _} (Raw.lam domain body) = refl
  roll-unroll {tmS _ _ _} (Raw.app fn arg) = refl
  roll-unroll {tmS _ _ _} (Raw.pair codomain left right) = refl
  roll-unroll {tmS _ _ _} (Raw.first p) = refl
  roll-unroll {tmS _ _ _} (Raw.second p) = refl
  roll-unroll {tmS _ _ _} (Raw.pathRefl value) = refl
  roll-unroll {tmS _ _ _} (Raw.pathSym proof) = refl
  roll-unroll {tmS _ _ _} (Raw.pathThen left right) = refl
  roll-unroll {tmS _ _ _} (Raw.coe family path value) = refl
  roll-unroll {tmS _ _ _} (Raw.coeSquare family square value) = refl
  roll-unroll {tmS _ _ _} (Raw.box Δ body) = refl
  roll-unroll {tmS _ _ _} (Raw.splice code σ) = refl
  roll-unroll {tmS _ _ _} (Raw.inst body σ) = refl
  roll-unroll {subS _ _ _} Raw.ident = refl
  roll-unroll {subS _ _ _} Raw.forget = refl
  roll-unroll {subS _ _ _} Raw.wk = refl
  roll-unroll {subS _ _ _} (Raw.cons σ value) = refl
  roll-unroll {subS _ _ _} (Raw.after σ τ) = refl

  unroll-roll : {s : Sort} (u : Layer Syntax s) → unroll {s} (roll u) ≡ u
  unroll-roll (node-empty , tt*) = refl
  unroll-roll (node-extend , Γ , a , tt*) = refl
  unroll-roll (node-name , tt*) = refl
  unroll-roll (node-boolT , tt*) = refl
  unroll-roll (node-evidence , key , tt*) = refl
  unroll-roll (node-piT , domain , codomain , tt*) = refl
  unroll-roll (node-sigmaT , domain , codomain , tt*) = refl
  unroll-roll (node-pathT , ty , left , right , tt*) = refl
  unroll-roll (node-codeT , Δ , code , tt*) = refl
  unroll-roll (node-tyInst , ty , σ , tt*) = refl
  unroll-roll (node-top , tt*) = refl
  unroll-roll (node-trueT , tt*) = refl
  unroll-roll (node-falseT , tt*) = refl
  unroll-roll (node-ifT , motive , condition , yes , no , tt*) = refl
  unroll-roll (node-lam , domain , body , tt*) = refl
  unroll-roll (node-app , fn , arg , tt*) = refl
  unroll-roll (node-pair , codomain , left , right , tt*) = refl
  unroll-roll (node-first , p , tt*) = refl
  unroll-roll (node-second , p , tt*) = refl
  unroll-roll (node-pathRefl , value , tt*) = refl
  unroll-roll (node-pathSym , proof , tt*) = refl
  unroll-roll (node-pathThen , left , right , tt*) = refl
  unroll-roll (node-coe , family , path , value , tt*) = refl
  unroll-roll (node-coeSquare , family , square , value , tt*) = refl
  unroll-roll (node-box , Δ , body , tt*) = refl
  unroll-roll (node-splice , code , σ , tt*) = refl
  unroll-roll (node-inst , body , σ , tt*) = refl
  unroll-roll (node-ident , tt*) = refl
  unroll-roll (node-forget , tt*) = refl
  unroll-roll (node-wk , tt*) = refl
  unroll-roll (node-cons , σ , value , tt*) = refl
  unroll-roll (node-after , σ , τ , tt*) = refl

  Syntax-layer : (s : Sort) → Syntax s ≃ Layer Syntax s
  Syntax-layer s = isoToEquiv (iso (unroll {s}) roll unroll-roll (roll-unroll {s}))
