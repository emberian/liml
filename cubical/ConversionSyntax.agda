{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import ResidentProtocol as RP

-- Relative syntax for a conversion whose primitive instructions belong to
-- S. A reply selects both the next cut and the code that runs there. A
-- sequencing binder sees the cut actually reached by its left operand.
module Language {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module P = RP.Protocol S
  open P using (World; Command; Answer; next)
  Family = World → Type ℓ

  data Script (A : Family) (x : World) : Type (ℓ-suc ℓ) where
    pure : A x → Script A x
    request : (o : Command x) → ((v : Answer x o) → Script A (next x o v)) → Script A x
    seq : {B : Family} → Script B x → ((z : World) → B z → Script A z) → Script A x

  normal : ∀ {A x} → Script A x → P.Program A x
  normal (pure a) = P.ret a
  normal (request o k) = P.call o (λ v → normal (k v))
  normal (seq s k) = P.bind (normal s) (λ z v → normal (k z v))

  emit : ∀ {A x} → P.Program A x → Script A x
  emit (P.ret a) = pure a
  emit (P.call o k) = request o (λ v → emit (k v))

  normal-emit : ∀ {A x} (p : P.Program A x) → normal (emit p) ≡ p
  normal-emit (P.ret _) = refl
  normal-emit (P.call o k) i = P.call o (λ v → normal-emit (k v) i)

  -- Exactly two administrative reductions. Primitive calls themselves
  -- survive normalization, even when the answer type is empty.
  infix 3 _≈_
  data _≈_ {A x} : Script A x → Script A x → Type (ℓ-suc ℓ) where
    path : ∀ {s t} → s ≡ t → s ≈ t
    reverse : ∀ {s t} → s ≈ t → t ≈ s
    chain : ∀ {s t u} → s ≈ t → t ≈ u → s ≈ u
    under-request : ∀ {o} {k h : (v : Answer x o) → Script A (next x o v)}
      → ((v : Answer x o) → k v ≈ h v) → request o k ≈ request o h
    under-seq : ∀ {B} {s t : Script B x} {k h : (z : World) → B z → Script A z}
      → s ≈ t → ((z : World) (b : B z) → k z b ≈ h z b) → seq s k ≈ seq t h
    return-into : ∀ {B : Family} (b : B x) (k : (z : World) → B z → Script A z)
      → seq (pure b) k ≈ k x b
    request-into : ∀ {B} (o : Command x) (f : (v : Answer x o) → Script B (next x o v))
      (k : (z : World) → B z → Script A z)
      → seq (request o f) k ≈ request o (λ v → seq (f v) k)

  sound : ∀ {A x} {s t : Script A x} → s ≈ t → normal s ≡ normal t
  sound (path p) = cong normal p
  sound (reverse d) = sym (sound d)
  sound (chain d e) = sound d ∙ sound e
  sound (under-request {o} hs) i = P.call o (λ v → sound (hs v) i)
  sound (under-seq u hs) i = P.bind (sound u i) (λ z b → sound (hs z b) i)
  sound (return-into _ _) = refl
  sound (request-into _ _ _) = refl

  private
    graft : ∀ {A B x} (p : P.Program A x) (k : (z : World) → A z → P.Program B z)
      → seq (emit p) (λ z v → emit (k z v)) ≈ emit (P.bind p k)
    graft (P.ret a) k = return-into a _
    graft (P.call o f) k = chain (request-into o _ _) (under-request (λ v → graft (f v) k))

  derives-normal : ∀ {A x} (s : Script A x) → s ≈ emit (normal s)
  derives-normal (pure _) = path refl
  derives-normal (request o k) = under-request (λ v → derives-normal (k v))
  derives-normal (seq u k) =
    chain (under-seq (derives-normal u) (λ z b → derives-normal (k z b))) (graft (normal u) _)

  complete : ∀ {A x} (s t : Script A x) → normal s ≡ normal t → s ≈ t
  complete s t h = chain (derives-normal s) (chain (path (cong emit h)) (reverse (derives-normal t)))

  unit : ∀ {A x} (s : Script A x) → seq s (λ _ → pure) ≈ s
  unit s = complete _ _ (P.bind-unit (normal s))

  associate : ∀ {A B D x} (p : Script A x) (k : (z : World) → A z → Script B z)
    (h : (z : World) → B z → Script D z)
    → seq (seq p k) h ≈ seq p (λ z a → seq (k z a) h)
  associate p k h = complete _ _ (P.bind-assoc (normal p) _ _)

  -- The space of normalized presentations. A source script has its own
  -- specified path to its readback; this construction retains all paths
  -- between normal trees, including higher cells already present in S.
  data Presentation (A : Family) (x : World) : Type (ℓ-suc ℓ) where
    source : Script A x → Presentation A x
    tree : P.Program A x → Presentation A x
    compute : (s : Script A x) → source s ≡ tree (normal s)

  read : ∀ {A x} → Presentation A x → P.Program A x
  read (source s) = normal s
  read (tree t) = t
  read (compute s i) = normal s

  roundtrip : ∀ {A x} (w : Presentation A x) → tree (read w) ≡ w
  roundtrip (source s) j = compute s (~ j)
  roundtrip (tree _) = refl
  roundtrip (compute s i) j = compute s (i ∨ ~ j)

  presentation : ∀ {A x} → Presentation A x ≃ P.Program A x
  presentation = isoToEquiv (iso read tree (λ _ → refl) roundtrip)
