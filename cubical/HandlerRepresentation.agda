{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerRepresentation where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import ResidentHandler as RH

-- An interpreter is allowed to choose its own effects and private state.
-- Its client may change or append a continuation on either side. These
-- laws characterize exactly which interpreters implement each primitive by
-- a resident program, uniformly in the source and destination result types.
module At {ℓ : Level} (S T : RP.Signature ℓ ℓ ℓ)
          (St : RP.Signature.World S → RP.Signature.World T → Type ℓ) where
  module L = RP.Protocol S
  module R = RP.Protocol T
  module H = RH.Between S T

  Src = L.World → Type ℓ
  Dst = R.World → Type ℓ
  Tail : Src → Dst → Type ℓ
  Tail A B = (x : L.World) (y : R.World) → St x y → A x → R.Program B y

  record Interpreter : Type (ℓ-suc ℓ) where
    field
      execute : {A : Src} {B : Dst} {x : L.World} {y : R.World}
        → L.Program A x → St x y → Tail A B → R.Program B y
      returns : ∀ {A B x y} (a : A x) (h : St x y) (k : Tail A B)
        → execute (L.ret a) h k ≡ k x y h a
      source-bind : ∀ {A C B x y} (p : L.Program A x) (g : (x : L.World) → A x → L.Program C x)
        (h : St x y) (k : Tail C B)
        → execute (L.bind p g) h k ≡ execute p h (λ x y h a → execute (g x a) h k)
      target-bind : ∀ {A B D x y} (p : L.Program A x) (h : St x y) (k : Tail A B)
        (g : (y : R.World) → B y → R.Program D y)
        → R.bind (execute p h k) g ≡ execute p h (λ x y h a → R.bind (k x y h a) g)

  -- This source probe asks only one question. Its reply records both the
  -- answer and the path from its designated successor to the actual cut.
  Origin : (x : L.World) → L.Command x → Src
  Origin x o z = Σ[ v ∈ L.Answer x o ] L.next x o v ≡ z

  probe : (x : L.World) (o : L.Command x) → L.Program (Origin x o) x
  probe x o = L.call o (λ v → L.ret (v , refl))

  AnswerAt : (x : L.World) → L.Command x → Dst
  AnswerAt x o y = Σ[ v ∈ L.Answer x o ] St (L.next x o v) y

  capture : ∀ {x o} → Tail (Origin x o) (AnswerAt x o)
  capture _ y h (v , p) = R.ret (v , subst (λ x → St x y) (sym p) h)

  module Recover (machine : Interpreter) where
    private module M = Interpreter machine

    handler : H.Handler ℓ
    H.Handler.State handler = St
    H.Handler.interpret handler {x} h o = M.execute (probe x o) h (capture {x} {o})

    module Impl = H.Using handler

    private
      plug : ∀ {A : Src} {x o} (f : (v : L.Answer x o) → L.Program A (L.next x o v))
        → (z : L.World) → Origin x o z → L.Program A z
      plug {A} f z (v , p) = subst (L.Program A) p (f v)

      plug-probe : ∀ {A : Src} {x} (o : L.Command x)
        (f : (v : L.Answer x o) → L.Program A (L.next x o v))
        → L.bind (probe x o) (plug {A = A} {x = x} {o = o} f) ≡ L.call o f
      plug-probe {A} o f i = L.call o (λ v → substRefl {B = L.Program A} (f v) i)

      shift : ∀ {A B x z} (p : x ≡ z) (t : L.Program A x) (y : R.World) (h : St z y) (k : Tail A B)
        → M.execute t (subst (λ x → St x y) (sym p) h) k ≡ M.execute (subst (L.Program A) p t) h k
      shift {A} {B} {x} p t y = J (λ z p → (h : St z y) (k : Tail A B)
        → M.execute t (subst (λ x → St x y) (sym p) h) k ≡ M.execute (subst (L.Program A) p t) h k)
        (λ h k → cong (λ h → M.execute t h k) (substRefl {B = λ x → St x y} h)
                ∙ cong (λ t → M.execute t h k) (sym (substRefl {B = L.Program A} t))) p

    represents : ∀ {A B x y} (p : L.Program A x) (h : St x y) (k : Tail A B)
      → Impl.runWith p h k ≡ M.execute p h k
    represents (L.ret a) h k = sym (M.returns a h k)
    represents {A} {x = x} (L.call o f) h k =
      (λ i → R.bind (M.execute (probe x o) h (capture {x} {o})) (λ y (v , h′) → represents (f v) h′ k i))
      ∙ M.target-bind (probe x o) h (capture {x} {o}) (λ y (v , h′) → M.execute (f v) h′ k)
      ∙ (λ i → M.execute (probe x o) h (λ z y h′ (v , p) → shift p (f v) y h′ k i))
      ∙ sym (M.source-bind (probe x o) (plug {A = A} {x = x} {o = o} f) h k)
      ∙ cong (λ t → M.execute t h k) (plug-probe o f)

  Methods = (x : L.World) (y : R.World) → St x y → (o : L.Command x) → R.Program (AnswerAt x o) y

  install : Methods → H.Handler ℓ
  H.Handler.State (install methods) = St
  H.Handler.interpret (install methods) {x} {y} = methods x y

  compile : Methods → Interpreter
  Interpreter.execute (compile methods) = H.Using.runWith (install methods)
  Interpreter.returns (compile methods) a h k = refl
  Interpreter.source-bind (compile methods) = H.Using.source-bind (install methods)
  Interpreter.target-bind (compile methods) = H.Using.target-bind (install methods)

  extract : Interpreter → Methods
  extract m x y h o = Interpreter.execute m (probe x o) h (capture {x} {o})

  recover-method : (methods : Methods) → extract (compile methods) ≡ methods
  recover-method methods i x y h o = law i
    where
    impl = methods x y h o
    law : extract (compile methods) x y h o ≡ impl
    law = (λ i → R.bind impl (λ z (v , t) → R.ret (v , substRefl {B = λ x → St x z} t i)))
        ∙ R.bind-unit impl

  -- Two compilers can differ in the proofs of their laws. The actual
  -- effectful programs they produce agree precisely when their probes do.
  SameRuns : Interpreter → Interpreter → Type (ℓ-suc ℓ)
  SameRuns m n = (A : Src) (B : Dst) (x : L.World) (y : R.World)
    (p : L.Program A x) (h : St x y) (k : Tail A B) →
    Interpreter.execute m p h k ≡ Interpreter.execute n p h k

  separate : ∀ {m n} → SameRuns m n → extract m ≡ extract n
  separate agree i x y h o = agree _ _ x y (probe x o) h (capture {x} {o}) i

  sufficient : ∀ {m n} → extract m ≡ extract n → SameRuns m n
  sufficient {m} {n} eq A B x y p h k = sym (Recover.represents m p h k)
    ∙ (λ i → Interpreter.execute (compile (eq i)) p h k)
    ∙ Recover.represents n p h k
