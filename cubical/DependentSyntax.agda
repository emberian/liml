{-# OPTIONS --cubical --safe --guardedness #-}
module DependentSyntax where

import FreeConversion

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)

-- A fixed ground signature consists of names and the evidence carried over
-- each name. The syntax retains constructors, including binders and suspended
-- code. Its indices give the family and the denotation that each constructor
-- must have. There is no constructor that inserts an arbitrary host function
-- as a term or an arbitrary host family as a type.
module Language {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  Fam : Type ℓ → Type (ℓ-suc ℓ)
  Fam G = G → Type ℓ

  Section : {G : Type ℓ} → Fam G → Type ℓ
  Section {G} A = (g : G) → A g

  -- Code at an explicit telescope is a separate type of values. A
  -- function with the same inputs and outputs cannot be spliced as code.
  record Closure {D : Type ℓ} (A : Fam D) : Type ℓ where
    constructor suspend
    field resume : Section A
  open Closure public

  Flag : Type ℓ
  Flag = Lift {j = ℓ} Bool

  caseFlag : (B : Flag → Type ℓ) (b : Flag) → B (lift true) → B (lift false) → B b
  caseFlag B (lift true)  yes no = yes
  caseFlag B (lift false) yes no = no

  -- Changing the scrutinee changes the result fiber. The two branch
  -- paths yield a dependent path over the change of scrutinee.
  caseFlag-cong : (B : Flag → Type ℓ) {b b′ : Flag} (p : b ≡ b′)
                  {u u′ : B (lift true)} {v v′ : B (lift false)} →
                  u ≡ u′ → v ≡ v′ →
                  PathP (λ i → B (p i)) (caseFlag B b u v) (caseFlag B b′ u′ v′)
  caseFlag-cong B p yes no i = caseFlag B (p i) (yes i) (no i)

  private
    variable
      G D E H : Type ℓ

  mutual
    data Con : Type ℓ → Type (ℓ-suc ℓ) where
      empty : Con Unit*
      extend : {A : Fam G} → Con G → Ty G A → Con (Σ G A)

    data Ty (G : Type ℓ) : Fam G → Type (ℓ-suc ℓ) where
      name : Ty G (λ _ → X)
      boolT : Ty G (λ _ → Flag)
      evidence : {v : G → X} → Tm G (λ _ → X) v → Ty G (λ g → F (v g))
      piT : {A : Fam G} {B : Fam (Σ G A)} → Ty G A → Ty (Σ G A) B →
              Ty G (λ g → (x : A g) → B (g , x))
      sigmaT : {A : Fam G} {B : Fam (Σ G A)} → Ty G A → Ty (Σ G A) B →
                 Ty G (λ g → Σ[ x ∈ A g ] B (g , x))
      pathT : {A : Fam G} {u v : Section A} → Ty G A → Tm G A u → Tm G A v →
                Ty G (λ g → u g ≡ v g)
      codeT : {A : Fam D} → Con D → Ty D A → Ty G (λ _ → Closure A)
      tyInst : {A : Fam D} {s : G → D} → Ty D A → Sub G D s → Ty G (λ g → A (s g))

    data Tm : (G : Type ℓ) → (A : Fam G) → Section A → Type (ℓ-suc ℓ) where
      top : {A : Fam D} → Tm (Σ D A) (λ z → A (fst z)) snd
      trueT  : Tm G (λ _ → Flag) (λ _ → lift true)
      falseT : Tm G (λ _ → Flag) (λ _ → lift false)
      ifT : {B : Fam (Σ G (λ _ → Flag))} {b : G → Flag}
            {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)} →
            Ty (Σ G (λ _ → Flag)) B → Tm G (λ _ → Flag) b →
            Tm G (λ g → B (g , lift true)) t → Tm G (λ g → B (g , lift false)) f →
            Tm G (λ g → B (g , b g)) (λ g → caseFlag (λ bit → B (g , bit)) (b g) (t g) (f g))
      lam : {A : Fam G} {B : Fam (Σ G A)} {v : Section B} →
              Ty G A → Tm (Σ G A) B v →
              Tm G (λ g → (x : A g) → B (g , x)) (λ g x → v (g , x))
      app : {A : Fam G} {B : Fam (Σ G A)} {f : (g : G) → (x : A g) → B (g , x)}
              {v : Section A} →
              Tm G (λ g → (x : A g) → B (g , x)) f → Tm G A v →
              Tm G (λ g → B (g , v g)) (λ g → f g (v g))
      pair : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)} →
               Ty (Σ G A) B → Tm G A u → Tm G (λ g → B (g , u g)) v →
               Tm G (λ g → Σ[ x ∈ A g ] B (g , x)) (λ g → u g , v g)
      first : {A : Fam G} {B : Fam (Σ G A)} {w : (g : G) → Σ[ x ∈ A g ] B (g , x)} →
                Tm G (λ g → Σ[ x ∈ A g ] B (g , x)) w → Tm G A (λ g → fst (w g))
      second : {A : Fam G} {B : Fam (Σ G A)} {w : (g : G) → Σ[ x ∈ A g ] B (g , x)} →
                 Tm G (λ g → Σ[ x ∈ A g ] B (g , x)) w →
                 Tm G (λ g → B (g , fst (w g))) (λ g → snd (w g))
      pathRefl : {A : Fam G} {u : Section A} → Tm G A u → Tm G (λ g → u g ≡ u g) (λ _ → refl)
      pathSym : {A : Fam G} {u v : Section A} {p : (g : G) → u g ≡ v g} →
                  Tm G (λ g → u g ≡ v g) p → Tm G (λ g → v g ≡ u g) (λ g → sym (p g))
      pathThen : {A : Fam G} {u v w : Section A}
                   {p : (g : G) → u g ≡ v g} {q : (g : G) → v g ≡ w g} →
                   Tm G (λ g → u g ≡ v g) p → Tm G (λ g → v g ≡ w g) q →
                   Tm G (λ g → u g ≡ w g) (λ g → p g ∙ q g)
      coe : {A : Fam G} {B : Fam (Σ G A)} {u v : Section A} {p : (g : G) → u g ≡ v g}
              {t : (g : G) → B (g , u g)} →
              Ty (Σ G A) B → Tm G (λ g → u g ≡ v g) p → Tm G (λ g → B (g , u g)) t →
              Tm G (λ g → B (g , v g)) (λ g → subst (λ x → B (g , x)) (p g) (t g))
      coeSquare : {A : Fam G} {B : Fam (Σ G A)} {u v : Section A}
                    {p q : (g : G) → u g ≡ v g} {h : (g : G) → p g ≡ q g}
                    {t : (g : G) → B (g , u g)} →
                    Ty (Σ G A) B → Tm G (λ g → p g ≡ q g) h → Tm G (λ g → B (g , u g)) t →
                    Tm G (λ g → subst (λ x → B (g , x)) (p g) (t g)
                              ≡ subst (λ x → B (g , x)) (q g) (t g))
                         (λ g → cong (λ r → subst (λ x → B (g , x)) r (t g)) (h g))
      box : {A : Fam D} {t : Section A} → Con D → Tm D A t →
              Tm G (λ _ → Closure A) (λ _ → suspend t)
      splice : {A : Fam D} {c : G → Closure A} {s : G → D} →
                 Tm G (λ _ → Closure A) c → Sub G D s →
                 Tm G (λ g → A (s g)) (λ g → resume (c g) (s g))
      inst : {A : Fam D} {t : Section A} {s : G → D} →
               Tm D A t → Sub G D s → Tm G (λ g → A (s g)) (λ g → t (s g))

    data Sub : (D G : Type ℓ) → (D → G) → Type (ℓ-suc ℓ) where
      ident : Sub G G (λ g → g)
      forget : Sub G Unit* (λ _ → tt*)
      wk : {A : Fam G} → Sub (Σ G A) G fst
      cons : {A : Fam G} {s : D → G} {t : (d : D) → A (s d)} →
               Sub D G s → Tm D (λ d → A (s d)) t → Sub D (Σ G A) (λ d → s d , t d)
      after : {s : G → H} {r : D → G} →
                Sub G H s → Sub D G r → Sub D H (λ d → s (r d))

  -- Syntax for lifting any substitution through an actual dependency. The
  -- extension on the left uses the reindexed type A[s].
  liftSub : {A : Fam G} {s : D → G} → Sub D G s →
              Sub (Σ D (λ d → A (s d))) (Σ G A) (λ z → s (fst z) , snd z)
  liftSub s = cons (after s wk) top

  sub1 : {A : Fam G} {v : Section A} → Tm G A v → Sub G (Σ G A) (λ g → g , v g)
  sub1 = cons ident

  meaning : {A : Fam G} {u : Section A} → Tm G A u → Section A
  meaning {u = u} _ = u

  -- Common witness environments retain the two names and the actual path
  -- that relates them. The last declaration depends on the first name.
  One : Type ℓ
  One = Σ (Unit* {ℓ}) (λ _ → X)
  Two = Σ One (λ _ → X)
  old₂ new₂ : Two → X
  old₂ z = snd (fst z)
  new₂ = snd
  Paths = Σ Two (λ z → old₂ z ≡ new₂ z)
  Env = Σ Paths (λ z → F (old₂ (fst z)))

  oldTerm : Tm Two (λ _ → X) old₂
  oldTerm = inst top wk
  moveType : Ty Two (λ z → old₂ z ≡ new₂ z)
  moveType = pathT name oldTerm top
  payloadType : Ty Paths (λ z → F (old₂ (fst z)))
  payloadType = evidence (inst oldTerm wk)

  envCon : Con Env
  envCon = extend (extend (extend (extend empty name) name) moveType) payloadType

  Output : Fam Env
  Output z = F (new₂ (fst (fst z)))

  Value : Section Output
  Value ((z , p) , a) = subst F p a

  carry : Tm Env Output Value
  carry = coe (evidence top) (inst top wk) top

  Input : Type ℓ
  Input = Σ[ x ∈ X ] Σ[ y ∈ X ] Σ[ p ∈ (x ≡ y) ] F x

  sourceEnv : Input → Env
  sourceEnv (x , y , p , a) = ((((tt* , x) , y) , p) , a)

  evalCarry : (i : Input) → F (fst (snd i))
  evalCarry i = meaning carry (sourceEnv i)

  carry-β : (x y : X) (p : x ≡ y) (u : F x) → evalCarry (x , y , p , u) ≡ subst F p u
  carry-β x y p u = refl

  -- Four nested object binders, with a genuinely dependent result type.
  Move : Type ℓ
  Move = (x y : X) → x ≡ y → F x → F y

  movePi : Ty Unit* (λ _ → Move)
  movePi = piT name (piT name (piT moveType (piT payloadType (evidence (inst (inst top wk) wk)))))

  abstractMove : Tm Unit* (λ _ → Move) (λ _ x y p a → subst F p a)
  abstractMove = lam name (lam name (lam moveType (lam payloadType carry)))

  Witness : Fam Env
  Witness z = Σ[ x ∈ X ] F x

  returned : Tm Env Witness (λ z → new₂ (fst (fst z)) , Value z)
  returned = pair (evidence top) (inst (inst top wk) wk) carry

  package : Tm Unit* (λ _ → Closure Output) (λ _ → suspend Value)
  package = box envCon carry

  -- Capture-avoiding simultaneous substitution can pass the open package
  -- across a context and instantiate it only when all inputs are in scope.
  rehydrate : {s : D → Env} → Sub D Env s →
              Tm D (λ d → Output (s d)) (λ d → Value (s d))
  rehydrate s = splice (inst package forget) s

  -- An open term whose result is itself a path. It takes two parallel
  -- paths and a square between them; those hypotheses have object types.
  Parallel = Σ Paths (λ z → old₂ (fst z) ≡ new₂ (fst z))
  Squares = Σ Parallel (λ z → snd (fst z) ≡ snd z)
  SquareEnv = Σ Squares (λ s → F (old₂ (fst (fst (fst s)))))
  parallelCon : Con Parallel
  parallelCon = extend (extend (extend (extend empty name) name) moveType) (tyInst moveType wk)
  squareCon : Con Squares
  squareCon = extend parallelCon (pathT (tyInst (tyInst moveType wk) wk) (inst top wk) top)
  squareEnvCon : Con SquareEnv
  squareEnvCon = extend squareCon (tyInst (tyInst payloadType wk) wk)

  leftPath rightPath : (s : SquareEnv) →
    old₂ (fst (fst (fst (fst s)))) ≡ new₂ (fst (fst (fst (fst s))))
  leftPath ((((_ , p) , _) , _) , _) = p
  rightPath (((_ , q) , _) , _) = q

  squareTerm : Tm SquareEnv (λ s → subst F (leftPath s) (snd s) ≡ subst F (rightPath s) (snd s))
                  (λ s → cong (λ r → subst F r (snd s)) (snd (fst s)))
  squareTerm = coeSquare (evidence top) (inst top wk) top

  evalCarrySquare : (x y : X) {p q : x ≡ y} (h : p ≡ q) (u : F x) →
    evalCarry (x , y , p , u) ≡ evalCarry (x , y , q , u)
  evalCarrySquare x y {p} {q} h u =
    meaning squareTerm ((((((tt* , x) , y) , p) , q) , h) , u)

  -- Generated object equations. A denotational path between arbitrary
  -- meanings is not an introduction rule. In particular a square remains
  -- an explicit proof-valued term; conversion only uses the rules below.
  data PrimitiveRule (G : Type ℓ) : {A : Fam G} {u v : Section A} → Tm G A u → Tm G A v →
                           Type (ℓ-suc ℓ) where
    rule-betaTrue : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) →
                 PrimitiveRule G (ifT motive trueT yes no) yes
    rule-betaFalse : {B : Fam (Σ G (λ _ → Flag))}
                 {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                 (motive : Ty (Σ G (λ _ → Flag)) B)
                 (yes : Tm G (λ g → B (g , lift true)) t)
                 (no : Tm G (λ g → B (g , lift false)) f) →
                 PrimitiveRule G (ifT motive falseT yes no) no
    rule-betaPi : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {b : Section B}
                (aT : Ty G A) (body : Tm (Σ G A) B b) (arg : Tm G A u) →
                PrimitiveRule G (app {B = B} (lam aT body) arg) (inst body (sub1 arg))
    rule-betaFst : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                PrimitiveRule G (first {B = B} (pair bT a b)) a
    rule-betaSnd : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                PrimitiveRule G (second {B = B} (pair bT a b)) b
    rule-betaBox : {A : Fam D} {t : Section A} {s : G → D}
                (Γ : Con D) (body : Tm D A t) (σ : Sub G D s) →
                PrimitiveRule G (splice (box Γ body) σ) (inst body σ)
    rule-betaCoe : {A : Fam G} {B : Fam (Σ G A)} {a : Section A} {b : (g : G) → B (g , a g)}
                (bT : Ty (Σ G A) B) (x : Tm G A a) (v : Tm G (λ g → B (g , a g)) b) →
                PrimitiveRule G (coe bT (pathRefl x) v) v
    rule-instId : {A : Fam G} {a : Section A} (t : Tm G A a) → PrimitiveRule G (inst t ident) t
    rule-instComp : {A : Fam E} {a : Section A} {r : D → E} {s : G → D}
                 (t : Tm E A a) (ρ : Sub D E r) (σ : Sub G D s) →
                 PrimitiveRule G (inst (inst t ρ) σ) (inst t (after ρ σ))
    rule-instTop : {A : Fam D} {s : G → D} {u : (g : G) → A (s g)} (σ : Sub G D s)
                (a : Tm G (λ g → A (s g)) u) → PrimitiveRule G (inst (top {A = A}) (cons σ a)) a
    rule-instLam : {A : Fam D} {B : Fam (Σ D A)} {s : G → D} {v : Section B}
                (aT : Ty D A) (body : Tm (Σ D A) B v) (σ : Sub G D s) →
                PrimitiveRule G (inst (lam aT body) σ)
                       (lam (tyInst aT σ) (inst body (liftSub {A = A} σ)))

  rule-sound : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
          PrimitiveRule G a b → (g : G) → meaning a g ≡ meaning b g
  rule-sound (rule-betaTrue _ _ _) g = refl
  rule-sound (rule-betaFalse _ _ _) g = refl
  rule-sound (rule-betaPi _ _ _) g = refl
  rule-sound (rule-betaFst _ _ _) g = refl
  rule-sound (rule-betaSnd _ _ _) g = refl
  rule-sound (rule-betaBox _ _ _) g = refl
  rule-sound (rule-betaCoe {B = B} _ _ v) g = substRefl {B = λ x → B (g , x)} (meaning v g)
  rule-sound (rule-instId _) g = refl
  rule-sound (rule-instComp _ _ _) g = refl
  rule-sound (rule-instTop _ _) g = refl
  rule-sound (rule-instLam _ _ _) g = refl

  private
    Context = Σ[ G ∈ Type ℓ ] Fam G
    Node : Context → Type (ℓ-suc ℓ)
    Node (G , A) = Σ[ a ∈ Section A ] Tm G A a
    Steps : (i : Context) → Node i → Node i → Type (ℓ-suc ℓ)
    Steps (G , A) x y = PrimitiveRule G (snd x) (snd y)

    Reindexing : Context → Type (ℓ-suc ℓ)
    Reindexing (G , A) = Σ[ D ∈ Type ℓ ] Σ[ s ∈ (D → G) ] Sub D G s
    target : (i : Context) → Reindexing i → Context
    target (G , A) (D , s , σ) = D , (λ d → A (s d))
    pull : (i : Context) (σ : Reindexing i) → Node i → Node (target i σ)
    pull (G , A) (D , s , σ) (u , a) = (λ d → u (s d)) , inst a σ


  module ConvTree = FreeConversion.Free Context Node Steps Reindexing target pull

  Conv : (G : Type ℓ) {A : Fam G} {u v : Section A} → Tm G A u → Tm G A v → Type (ℓ-suc ℓ)
  Conv G {A} {u} {v} a b = ConvTree.Deriv (G , A) (u , a) (v , b)
  pattern same {u} a = ConvTree.unit (u , a)
  pattern inverse e = ConvTree.opp e
  pattern through e f = ConvTree.seq e f
  pattern computeRule r = ConvTree.atom r
  pattern reindexConv {s} σ e = ConvTree.reindex (_ , s , σ) e

  pattern betaTrue {B} {t} {f} m y n = computeRule (rule-betaTrue {B = B} {t = t} {f = f} m y n)
  pattern betaFalse {B} {t} {f} m y n = computeRule (rule-betaFalse {B = B} {t = t} {f = f} m y n)
  pattern betaPi {A} {B} {u} {b} aT t a = computeRule (rule-betaPi {A = A} {B = B} {u = u} {b = b} aT t a)
  pattern betaFst {A} {B} {u} {v} bT a b = computeRule (rule-betaFst {A = A} {B = B} {u = u} {v = v} bT a b)
  pattern betaSnd {A} {B} {u} {v} bT a b = computeRule (rule-betaSnd {A = A} {B = B} {u = u} {v = v} bT a b)
  pattern betaBox {D} {A} {t} {s} c t′ s′ = computeRule (rule-betaBox {D = D} {A = A} {t = t} {s = s} c t′ s′)
  pattern betaCoe {A} {B} {a} {b} bT x v = computeRule (rule-betaCoe {A = A} {B = B} {a = a} {b = b} bT x v)
  pattern instId {A} {a} t = computeRule (rule-instId {A = A} {a = a} t)
  pattern instComp {E} {D} {A} {a} {r} {s} t ρ σ = computeRule (rule-instComp {E = E} {D = D} {A = A} {a = a} {r = r} {s = s} t ρ σ)
  pattern instTop {D} {A} {s} {u} σ a = computeRule (rule-instTop {D = D} {A = A} {s = s} {u = u} σ a)
  pattern instLam {D} {A} {B} {s} {v} aT b σ = computeRule (rule-instLam {D = D} {A = A} {B = B} {s = s} {v = v} aT b σ)

  pathMotive : ConvTree.Motive ℓ
  pathMotive {G , A} {x} {y} e = (g : G) → fst x g ≡ fst y g

  pathAlg : ConvTree.Algebra pathMotive
  ConvTree.Algebra.unit-case pathAlg x g = refl
  ConvTree.Algebra.inv-case pathAlg e p g = sym (p g)
  ConvTree.Algebra.seq-case pathAlg e f p q g = p g ∙ q g
  ConvTree.Algebra.primitive-case pathAlg r g = rule-sound r g
  ConvTree.Algebra.sub-case pathAlg (D , s , σ) e p d = p (s d)

  sound : ∀ {G : Type ℓ} {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    → Conv G a b → (g : G) → meaning a g ≡ meaning b g
  sound = ConvTree.fold pathAlg

  -- Push a substitution through the term tree. At an object binder use its
  -- lifted substitution; at a quotation keep the quoted context intact.
  -- A variable under an arbitrary explicit environment stays neutral. This
  -- pass need not normalise the types and substitutions that index a term.
  specialise : {A : Fam G} {v : Section A} {s : D → G} →
               Tm G A v → Sub D G s → Tm D (λ d → A (s d)) (λ d → v (s d))
  specialise top σ = inst top σ
  specialise trueT σ = trueT
  specialise falseT σ = falseT
  specialise (ifT motive condition yes no) σ =
    ifT (tyInst motive (liftSub {A = λ _ → Flag} σ))
        (specialise condition σ) (specialise yes σ) (specialise no σ)
  specialise (lam {A = A} a b) σ = lam (tyInst a σ) (specialise b (liftSub {A = A} σ))
  specialise {s = s} (app {B = B} f a) σ = app {B = λ z → B (s (fst z) , snd z)} (specialise f σ) (specialise a σ)
  specialise (pair {A = A} bT a b) σ =
    pair (tyInst bT (liftSub {A = A} σ)) (specialise a σ) (specialise b σ)
  specialise {s = s} (first {B = B} p) σ = first {B = λ z → B (s (fst z) , snd z)} (specialise p σ)
  specialise {s = s} (second {B = B} p) σ = second {B = λ z → B (s (fst z) , snd z)} (specialise p σ)
  specialise (pathRefl a) σ = pathRefl (specialise a σ)
  specialise (pathSym p) σ = pathSym (specialise p σ)
  specialise (pathThen p q) σ = pathThen (specialise p σ) (specialise q σ)
  specialise (coe {A = A} bT p a) σ =
    coe (tyInst bT (liftSub {A = A} σ)) (specialise p σ) (specialise a σ)
  specialise (coeSquare {A = A} bT h a) σ =
    coeSquare (tyInst bT (liftSub {A = A} σ)) (specialise h σ) (specialise a σ)
  specialise (box Γ t) σ = box Γ t
  specialise (splice c ρ) σ = splice (specialise c σ) (after ρ σ)
  specialise (inst t ρ) σ = specialise t (after ρ σ)

  specialise-compose : {A : Fam G} {v : Section A} {s : D → G} {r : H → D}
                         (t : Tm G A v) (σ : Sub D G s) (ρ : Sub H D r) →
                         meaning (specialise (specialise t σ) ρ) ≡ meaning (specialise t (after σ ρ))
  specialise-compose t σ ρ = refl

  -- Apply the same capture-avoiding substitution to formation derivations.
  -- A quoted telescope forms a lexical boundary for its result type.
  specialiseTy : {A : Fam G} {s : D → G} → Ty G A → Sub D G s → Ty D (λ d → A (s d))
  specialiseTy name σ = name
  specialiseTy boolT σ = boolT
  specialiseTy (evidence a) σ = evidence (specialise a σ)
  specialiseTy (piT {A = A} a b) σ = piT (specialiseTy a σ) (specialiseTy b (liftSub {A = A} σ))
  specialiseTy (sigmaT {A = A} a b) σ = sigmaT (specialiseTy a σ) (specialiseTy b (liftSub {A = A} σ))
  specialiseTy (pathT a x y) σ = pathT (specialiseTy a σ) (specialise x σ) (specialise y σ)
  specialiseTy (codeT Γ a) σ = codeT Γ a
  specialiseTy (tyInst a ρ) σ = specialiseTy a (after ρ σ)

  -- Any definable dependent observation respects a generated equation.
  -- The result family itself moves when an observation reads its argument.
  observe-conversion : {A : Fam G} {B : Fam (Σ G A)} {u v : Section A}
    {a : Tm G A u} {b : Tm G A v} {w : Section B} (k : Tm (Σ G A) B w) (e : Conv G a b) (g : G) →
    PathP (λ i → B (g , sound e g i)) (meaning (inst k (sub1 a)) g) (meaning (inst k (sub1 b)) g)
  observe-conversion k e g i = meaning k (g , sound e g i)
