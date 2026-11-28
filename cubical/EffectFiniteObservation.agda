{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; isEquiv; equiv-proof)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Empty.Base as E using (⊥*)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ≡PropEquiv; isEmbeddingFstΣProp)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import Cubical.HITs.PropositionalTruncation as T
import ReflectedRelationBase as Base
import ResidentProtocol as RP

module For {w c r a : Level} (S : RP.Signature w c r) (A : RP.Signature.World S → Type a) where
  module P = RP.Protocol S
  open P using (World; Command; Answer; next; ret; call)
  Body = P.Program A
  level = ℓ-max w (ℓ-max c (ℓ-max r a))

  -- At its cutoff a frustum marks the unexamined subtree, including when
  -- there would actually be a return there. Each query keeps its type and
  -- every possible answer gives its own next world.
  Prefix : ℕ → World → Type level
  Prefix zero _ = Unit*
  Prefix (suc n) x =
    A x ⊎ (Σ[ o ∈ Command x ] ((v : Answer x o) → Prefix n (next x o v)))

  observe : (n : ℕ) {x : World} → Body x → Prefix n x
  observe zero _ = tt*
  observe (suc n) (ret z) = inl z
  observe (suc n) (call o k) = inr (o , (λ v → observe n (k v)))

  Total : (n : ℕ) {x : World} → Prefix n x → Type r
  Total zero _ = ⊥*
  Total (suc n) (inl _) = Unit*
  Total (suc n) (inr (o , k)) = (v : _) → Total n (k v)

  total-prop : ∀ n {x} (f : Prefix n x) → isProp (Total n f)
  total-prop zero _ ()
  total-prop (suc n) (inl _) _ _ = refl
  total-prop (suc n) (inr (o , k)) = isPropΠ (λ v → total-prop n (k v))

  Bounds : (n : ℕ) {x : World} → Body x → Type r
  Bounds n p = Total n (observe n p)

  rebuild : (n : ℕ) {x : World} (f : Prefix n x) → Total n f → Body x
  rebuild zero _ ()
  rebuild (suc n) (inl z) _ = ret z
  rebuild (suc n) (inr (o , k)) b = call o (λ v → rebuild n (k v) (b v))

  restore : ∀ n {x} (p : Body x) (b : Bounds n p) → rebuild n (observe n p) b ≡ p
  restore zero _ ()
  restore (suc n) (ret _) _ = refl
  restore (suc n) (call o k) b i = call o (λ v → restore n (k v) (b v) i)

  reproduce : ∀ n {x} (f : Prefix n x) (b : Total n f) → observe n (rebuild n f b) ≡ f
  reproduce zero _ ()
  reproduce (suc n) (inl _) _ = refl
  reproduce (suc n) (inr (o , k)) b i = inr (o , (λ v → reproduce n (k v) (b v) i))

  complete-prefix : ∀ n {x} → (Σ[ p ∈ Body x ] Bounds n p) ≃ (Σ[ f ∈ Prefix n x ] Total n f)
  complete-prefix n = isoToEquiv (iso (λ z → observe n (fst z) , snd z)
      (λ { (f , b) → rebuild n f b , subst (Total n) (sym (reproduce n f b)) b })
      (λ { (f , b) → Σ≡Prop (total-prop n) (reproduce n f b) })
      (λ { (p , b) → Σ≡Prop (λ q → total-prop n (observe n q)) (restore n p b) }))

  -- The underlying path spaces, including all their higher paths. The
  -- forward action observes the given path point by point.
  paths : (n : ℕ) {x : World} (p q : Body x) (bp : Bounds n p) (bq : Bounds n q)
        → (p ≡ q) ≃ (observe n p ≡ observe n q)
  paths n p q bp bq =
    Σ≡PropEquiv (λ s → total-prop n (observe n s)) {u = p , bp} {v = q , bq}
    ∙ₑ congEquiv (complete-prefix n)
    ∙ₑ ((cong fst) , isEmbeddingFstΣProp (total-prop n))

  observes-paths : (n : ℕ) {x : World} (p q : Body x) → Bounds n p → Bounds n q
    → isEquiv (cong {x = p} {y = q} (observe n))
  observes-paths n p q bp bq = paths n p q bp bq .snd

  -- An arbitrary rival suffices. For each putative observed comparison,
  -- transport completeness to that rival, then contract its entire fiber
  -- of possible lifts through observation.
  full-at : (n : ℕ) {x : World} (p q : Body x) → Bounds n p
          → isEquiv (cong {x = p} {y = q} (observe n))
  full-at n p q bp .equiv-proof h =
    observes-paths n p q bp (subst (Total n) h bp) .equiv-proof h

  reflects : ∀ n {x} (p q : Body x) → Bounds n p → observe n p ≡ observe n q → p ≡ q
  reflects n p q b eq =
    sym (restore n p b)
    ∙ cong (λ z → rebuild n (fst z) (snd z))
           (Σ≡Prop (total-prop n) {v = observe n q , subst (Total n) eq b} eq)
    ∙ restore n q (subst (Total n) eq b)

  extend : ∀ n {x} (p : Body x) → Bounds n p → Bounds (suc n) p
  extend zero _ ()
  extend (suc n) (ret z) _ = tt*
  extend (suc n) (call o k) b v = extend n (k v) (b v)

  pad : (extra n : ℕ) {x : World} (p : Body x) → Bounds n p → Bounds (extra + n) p
  pad zero n p b = b
  pad (suc k) n p b = extend (k + n) p (pad k n p b)

-- Uniformity quantifies over models *and* open environments. A call
-- extends the telescope with its actual answer. The chosen bound for its
-- source continuation already covers every such extension.
module Source {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module O = Base.Over Atom Edge
  module S = O.S

  module At (K : O.Ground m) {Γ : S.Con}
            (a : S.Ty (S.names Γ)) (γ : O.Sem.Env K Γ) =
    For (O.Sem.signature K) (λ w → O.Sem.El K a (γ , w))

  Uniform : ∀ {Γ x a} → S.Cmd Γ x a → ℕ → Type _
  Uniform {a = a} c n = (K : O.Ground m) (γ : O.Sem.Env K _) →
    At.Bounds K a γ n (O.Sem.execute K c γ)

  Finite : ∀ {Γ x a} → S.Cmd Γ x a → Type _
  Finite c = T.∥ Σ ℕ (Uniform c) ∥₁

  combine : ∀ {Γ x a} {l r : S.Cmd Γ x a} (flag : S.Tm Γ (S.bool Γ))
          → Finite l → Finite r → Finite (S.branch flag l r)
  combine {Γ} {a = a} {l} {r} flag = T.map2 join
    where
    join : Σ ℕ (Uniform l) → Σ ℕ (Uniform r) → Σ ℕ (Uniform (S.branch flag l r))
    join (i , lb) (j , rb) = (i + j) , both
      where
      both : Uniform (S.branch flag l r) (i + j)
      both K γ with lower (O.Sem.val K flag γ)
      ... | true  = subst (λ d → At.Bounds K a γ d (O.Sem.execute K l γ))
                          (+-comm j i) (At.pad K a γ j i (O.Sem.execute K l γ) (lb K γ))
      ... | false = At.pad K a γ i j (O.Sem.execute K r γ) (rb K γ)

  -- Choosing a syntactic maximum as data would have to respect the
  -- quotient equation discarding a known dead arm. Existence of a
  -- common finite bound descends along both branch equations.
  bounded : ∀ {Γ x a} (c : S.Cmd Γ x a) → Finite c
  bounded (S.done _) = T.∣ 1 , (λ _ _ → tt*) ∣₁
  bounded (S.branch b l r) = combine {l = l} {r = r} b (bounded l) (bounded r)
  bounded (S.call q u route k) = T.map (λ { (n , b) → suc n , (λ K γ v → b K (γ , v)) }) (bounded k)
  bounded (S.branch-true l r i) = isProp→PathP
    (λ j → T.isPropPropTrunc {A = Σ ℕ (Uniform (S.branch-true l r j))})
    (combine {l = l} {r = r} (S.bit true) (bounded l) (bounded r)) (bounded l) i
  bounded (S.branch-false l r i) = isProp→PathP
    (λ j → T.isPropPropTrunc {A = Σ ℕ (Uniform (S.branch-false l r j))})
    (combine {l = l} {r = r} (S.bit false) (bounded l) (bounded r)) (bounded r) i

  -- One horizon separates all higher observations of this source against
  -- arbitrary semantic candidates, simultaneously in every interpretation.
  full-cut : ∀ {Γ x a} (c : S.Cmd Γ x a) →
    T.∥ Σ[ n ∈ ℕ ] ((K : O.Ground m) (γ : O.Sem.Env K Γ)
      (q : At.Body K a γ (O.Sem.val-key K x γ)) →
      isEquiv (cong {x = O.Sem.execute K c γ} {y = q} (At.observe K a γ n))) ∥₁
  full-cut {a = a} c = T.map (λ { (n , b) → n , (λ K γ q →
      At.full-at K a γ n (O.Sem.execute K c γ) q (b K γ)) }) (bounded c)
