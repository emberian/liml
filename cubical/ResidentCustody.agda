{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCustody where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import ResidentProtocol as RP
import HandlerFrontier as F

-- A warrant can change the authority available to subsequent calls.
-- Two ways of licensing the same public reply can leave different states.
record Policy {ℓ} (S : RP.Signature ℓ ℓ ℓ) : Type (ℓ-suc ℓ) where
  private module P = RP.Protocol S
  field
    State : P.World → Type ℓ
    Grant : ∀ {x} → State x → (o : P.Command x) → P.Answer x o → Type ℓ
    spend : ∀ {x} (d : State x) (o : P.Command x) (v : P.Answer x o)
          → Grant d o v → State (P.next x o v)

module Under {ℓ} {S : RP.Signature ℓ ℓ ℓ} (policy : Policy S) where
  module P = RP.Protocol S
  module C = F.Checkpoints S
  open Policy policy

  -- A charged program runs in the ordinary dependent protocol calculus.
  -- The custodian remains private to the lifting of the client.
  charged : RP.Signature ℓ ℓ ℓ
  RP.Signature.World charged = Σ P.World State
  RP.Signature.Command charged (x , d) = P.Command x
  RP.Signature.Answer charged (x , d) o = Σ[ v ∈ P.Answer x o ] Grant d o v
  RP.Signature.next charged (x , d) o (v , g) = P.next x o v , spend d o v g
  module R = RP.Protocol charged

  watch : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) (d : State x)
        → R.Program (λ xd → A (fst xd)) (x , d)
  watch (P.ret v) d = R.ret v
  watch (P.call o f) d = R.call o λ (v , g) → watch (f v) (spend d o v g)

  watch-bind : ∀ {a b x} {A : P.World → Type a} {B : P.World → Type b}
    (p : P.Program A x) (d : State x) (k : (y : P.World) → A y → P.Program B y) →
    watch (P.bind p k) d ≡ R.bind (watch p d) (λ yd v → watch (k (fst yd) v) (snd yd))
  watch-bind (P.ret v) d k = refl
  watch-bind (P.call o f) d k i = R.call o λ (v , g) → watch-bind (f v) (spend d o v g) k i

  Receipts : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) → State x → P.Play p → Type ℓ
  Receipts (P.ret _) d _ = Unit*
  Receipts (P.call o f) d (v , t) = Σ[ g ∈ Grant d o v ] Receipts (f v) (spend d o v g) t

  -- Retain the complete ordinary history, including its paths. The fiber
  -- over one such history consists of exactly the legal warrant chains.
  decorate : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) (d : State x) →
    R.Play (watch p d) ≃ (Σ[ t ∈ P.Play p ] Receipts p d t)
  decorate (P.ret v) d = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
  decorate (P.call o f) d = Σ-cong-equiv-snd (λ (v , g) → decorate (f v) (spend d o v g))
    ∙ₑ isoToEquiv (iso (λ { ((v , g) , t , gs) → (v , t) , g , gs })
      (λ { ((v , t) , g , gs) → (v , g) , t , gs }) (λ _ → refl) (λ _ → refl))

  erase : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) (d : State x) →
    R.Play (watch p d) → P.Play p
  erase p d u = fst (fst (decorate p d) u)

  exact : ∀ {a x} {A : P.World → Type a} (p : P.Program A x) (d : State x) (t : P.Play p) →
    fiber (erase p d) t ≃ Receipts p d t
  exact p d t = Σ-cong-equiv-fst {B = λ u → fst u ≡ t} (decorate p d)
    ∙ₑ invEquiv (fiberProjEquiv _ (Receipts p d) t)

  -- Check the original chronological prefix under the receiving policy.
  -- A finished handler hands its remaining budget back to its caller.
  PrefixGrants : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x)
    → State x → C.Trace n p → Type ℓ
  PrefixGrants zero p d _ = Unit*
  PrefixGrants (suc n) (P.ret _) d _ = Unit*
  PrefixGrants (suc n) (P.call o f) d (v , s) =
    Σ[ g ∈ Grant d o v ] PrefixGrants n (f v) (spend d o v g) s

  remaining : ∀ {a x} {A : P.World → Type a} (n : ℕ) (p : P.Program A x)
    (d : State x) (s : C.Trace n p) → PrefixGrants n p d s → State (fst (C.after n p s))
  remaining zero p d s _ = d
  remaining (suc n) (P.ret _) d s _ = d
  remaining (suc n) (P.call o f) d (v , s) (g , gs) = remaining n (f v) (spend d o v g) s gs

  module Capture {a b} {A : P.World → Type a} {B : P.World → Type b}
      (k : (x : P.World) → A x → P.Program B x) where
    module K = C.Pending k
    Tail : ∀ {x} (n : ℕ) (p : P.Program A x) (d : State x) (s : C.Trace n p) → Type ℓ
    Tail n p d s = Σ[ gs ∈ PrefixGrants n p d s ] R.Play (watch (K.resume n p s) (remaining n p d s gs))

    -- Decompose actual licensed runs, including runs suspended halfway
    -- through the method while the independently linked client is waiting.
    split : ∀ {x} (n : ℕ) (p : P.Program A x) (d : State x) →
      R.Play (watch (P.bind p k) d) ≃ (Σ[ s ∈ C.Trace n p ] Tail n p d s)
    split zero p d = isoToEquiv (iso (λ u → tt* , tt* , u) (λ v → snd (snd v)) (λ _ → refl) (λ _ → refl))
    split (suc n) (P.ret v) d = isoToEquiv (iso (λ u → tt* , tt* , u)
      (λ v → snd (snd v)) (λ _ → refl) (λ _ → refl))
    split (suc n) (P.call o f) d =
      Σ-cong-equiv-snd (λ (v , g) → split n (f v) (spend d o v g)) ∙ₑ
      isoToEquiv (iso (λ { ((v , g) , s , gs , tail) → (v , s) , (g , gs) , tail })
        (λ { ((v , s) , (g , gs) , tail) → (v , g) , s , gs , tail }) (λ _ → refl) (λ _ → refl))

    photograph : ∀ {x} (n : ℕ) (p : P.Program A x) (d : State x) →
      R.Play (watch (P.bind p k) d) → C.Trace n p
    photograph n p d u = K.inspect n p (erase (P.bind p k) d u)

    corresponds : ∀ {x} (n : ℕ) (p : P.Program A x) (d : State x) (u : R.Play (watch (P.bind p k) d)) →
      photograph n p d u ≡ fst (fst (split n p d) u)
    corresponds zero p d u = refl
    corresponds (suc n) (P.ret v) d u = refl
    corresponds (suc n) (P.call o f) d ((v , g) , t) = cong (v ,_) (corresponds n (f v) (spend d o v g) t)

    reissue : ∀ {x} (n : ℕ) (p : P.Program A x) (d : State x) (s : C.Trace n p) →
      fiber (photograph n p d) s ≃ Tail n p d s
    reissue n p d s = pathToEquiv (cong (λ read → fiber read s) (funExt (corresponds n p d)))
      ∙ₑ Σ-cong-equiv-fst {B = λ t → fst t ≡ s} (split n p d)
      ∙ₑ invEquiv (fiberProjEquiv _ (Tail n p d) s)
      where open import Cubical.Foundations.Univalence using (pathToEquiv)
