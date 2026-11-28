{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteBlock where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentLanguage

module For {m : Level} (X : Type m) (F : X → Type m) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  module P = M.P

  -- Each individual query has a destination and the requisite warrant.
  -- The enclosing computation remains at x when the reply arrives.
  data Activity (x : X) : Type m where
    done : Activity x
    send : (q : X) → F (gate x q) → (F q → Activity x) → Activity x

  compose : ∀ {x} → Activity x → Activity x → Activity x
  compose done c = c
  compose (send q u k) c = send q u (λ v → compose (k v) c)

  times : ∀ {x} → ℕ → Activity x → Activity x
  times zero b = done
  times (suc n) b = compose b (times n b)

  lower : ∀ {a x} {A : X → Type a} → Activity x → P.Program A x → P.Program A x
  lower done t = t
  lower {x = x} (send q u k) t = P.call (q , u , λ _ → x) (λ v → lower (k v) t)

  lower-compose : ∀ {a x} {A : X → Type a} (b c : Activity x) (t : P.Program A x) →
    lower (compose b c) t ≡ lower b (lower c t)
  lower-compose done c t = refl
  lower-compose {x = x} (send q u k) c t i =
    P.call (q , u , λ _ → x) (λ v → lower-compose (k v) c t i)

  -- A block's source history records each actual reply in issue order.
  Story : ∀ {x} → Activity x → Type m
  Story done = Unit*
  Story (send q u k) = Σ[ v ∈ F q ] Story (k v)

  cost : ∀ {x} (b : Activity x) → Story b → ℕ
  cost done _ = zero
  cost (send q u k) (v , r) = suc (cost (k v) r)

  -- These rules establish the same decomposition for a source block,
  -- for a source sequence and for its semantic execution with a tail.
  private
    module Segment {x : X} (Tail : Type m) (R : Activity x → Type m)
                   (stop : Tail ≃ R done)
                   (more : (q : X) (u : F (gate x q)) (k : F q → Activity x) →
                     (Σ[ v ∈ F q ] R (k v)) ≃ R (send q u k)) where
      assemble : (b : Activity x) → (Story b × Tail) ≃ R b
      assemble done = isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl)) ∙ₑ stop
      assemble (send q u k) =
        isoToEquiv (iso (λ { ((v , r) , t) → v , r , t })
                        (λ { (v , r , t) → (v , r) , t })
                        (λ _ → refl) (λ _ → refl))
        ∙ₑ Σ-cong-equiv-snd (λ v → assemble (k v))
        ∙ₑ more q u k

  compose-equiv : ∀ {x} (b c : Activity x) → (Story b × Story c) ≃ Story (compose b c)
  compose-equiv c d = Segment.assemble (Story d) (λ b → Story (compose b d))
                                       (idEquiv _) (λ _ _ _ → idEquiv _) c

  run-equiv : ∀ {a x} {A : X → Type a} (b : Activity x) (t : P.Program A x) →
    (Story b × P.Play t) ≃ P.Play (lower b t)
  run-equiv b t = Segment.assemble (P.Play t) (λ b → P.Play (lower b t))
                                    (idEquiv _) (λ _ _ _ → idEquiv _) b

  count : ∀ {a x} {A : X → Type a} (t : P.Program A x) → P.Play t → ℕ
  count (P.ret _) _ = zero
  count (P.call o k) (v , r) = suc (count (k v) r)

  grade-add : ∀ {a x} {A : X → Type a} (b : Activity x) (t : P.Program A x)
    (s : Story b) (r : P.Play t) →
    count (lower b t) (run-equiv b t .fst (s , r)) ≡ cost b s + count t r
  grade-add done t _ r = refl
  grade-add (send q u k) t (v , s) r = cong suc (grade-add (k v) t s r)

  compose-cost : ∀ {x} (b c : Activity x) (s : Story b) (t : Story c) →
    cost (compose b c) (compose-equiv b c .fst (s , t)) ≡ cost b s + cost c t
  compose-cost done c _ t = refl
  compose-cost (send q u k) c (v , s) t = cong suc (compose-cost (k v) c s t)

  outcome : ∀ {a x} {A : X → Type a} (b : Activity x) (t : P.Program A x)
    (s : Story b) (r : P.Play t) →
    Path (Σ X A) (P.end (lower b t) (run-equiv b t .fst (s , r)) ,
                   P.value (lower b t) (run-equiv b t .fst (s , r)))
                 (P.end t r , P.value t r)
  outcome done t _ r = refl
  outcome (send q u k) t (v , s) r = outcome (k v) t s r

  -- The count used by times may have come from an earlier request.
  -- Its grade is the sum of the actual n iteration histories. Each copy
  -- can take a different branch and consume a different number of calls.
  Histories : ∀ {x} → ℕ → Activity x → Type m
  Histories zero b = Unit*
  Histories (suc n) b = Story b × Histories n b

  times-equiv : ∀ {x} (n : ℕ) (b : Activity x) → Histories n b ≃ Story (times n b)
  times-equiv zero b = idEquiv _
  times-equiv (suc n) b = Σ-cong-equiv-snd (λ _ → times-equiv n b) ∙ₑ compose-equiv b (times n b)

  sum-cost : ∀ {x} (n : ℕ) (b : Activity x) → Histories n b → ℕ
  sum-cost zero b _ = zero
  sum-cost (suc n) b (s , ss) = cost b s + sum-cost n b ss

  times-cost : ∀ {x} (n : ℕ) (b : Activity x) (ss : Histories n b) →
    cost (times n b) (times-equiv n b .fst ss) ≡ sum-cost n b ss
  times-cost zero b _ = refl
  times-cost (suc n) b (s , ss) = compose-cost b (times n b) s (times-equiv n b .fst ss)
                                 ∙ cong (cost b s +_) (times-cost n b ss)
