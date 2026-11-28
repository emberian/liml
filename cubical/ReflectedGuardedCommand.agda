{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedCommand where

open import Cubical.Foundations.Prelude hiding (Sub; empty; comp)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedOpenGuard
import ReflectedRequestSubstitution

module For {ℓ} (Name : Type ℓ) (Edge : Name → Name → Type ℓ) where
  module G = ReflectedOpenGuard.For Name Edge
  module N = ReflectedRequestSubstitution.For Name Edge
  open G.O.S

  -- The two literal paths are required by the original command presentation.
  -- Tests can additionally refer to reflected terms under an arbitrary
  -- earlier substitution. Types, keys and pure terms are the original ones.
  data Command : (Γ : Con) → Key Γ → Ty (names Γ) → Type ℓ where
    ret : ∀ {Γ x a} → Tm Γ (pull a (plug x)) → Command Γ x a
    ask : ∀ {Γ x a} (q : Key Γ) → Tm Γ (reply (gate x q)) →
      (r : Key (Γ ▻ reply q)) → Command (Γ ▻ reply q) r (pull a (lift-name drop)) → Command Γ x a
    test : ∀ {Γ x a} → G.Test Γ → Command Γ x a → Command Γ x a → Command Γ x a
    yes : ∀ {Δ Γ x a} (σ : Sub Γ Δ) (l r : Command Γ x a) →
      test (G.observe G.here (bit true) σ) l r ≡ l
    no : ∀ {Δ Γ x a} (σ : Sub Γ Δ) (l r : Command Γ x a) →
      test (G.observe G.here (bit false) σ) l r ≡ r

  include : ∀ {Γ x a} → Cmd Γ x a → Command Γ x a
  include (done v) = ret v
  include (call q w r c) = ask q w r (include c)
  include (branch b l r) = test (G.old b) (include l) (include r)
  include (branch-true l r i) = yes ident (include l) (include r) i
  include (branch-false l r i) = no ident (include l) (include r) i

  -- Normal request bodies have one ticket result at their current key.
  -- A neutral case remains inspectable before any environment is supplied.
  data Tree (Γ : Con) (x : Key Γ) : Type ℓ where
    give : Tm Γ (reply x) → Tree Γ x
    issue : (q : Key Γ) → Tm Γ (reply (gate x q)) →
      (r : Key (Γ ▻ reply q)) → Tree (Γ ▻ reply q) r → Tree Γ x
    case′ : G.Test Γ → Tree Γ x → Tree Γ x → Tree Γ x
    case-true : ∀ {Δ} (σ : Sub Γ Δ) (l r : Tree Γ x) →
      case′ (G.observe G.here (bit true) σ) l r ≡ l
    case-false : ∀ {Δ} (σ : Sub Γ Δ) (l r : Tree Γ x) →
      case′ (G.observe G.here (bit false) σ) l r ≡ r

  reindex : ∀ {Γ Δ x} → Tree Γ x → (σ : Sub Δ Γ) → Tree Δ (at x σ)
  reindex {x = x} (give v) σ = give (N.ticket x σ v)
  reindex {x = x} (issue q w r k) σ =
    issue (at q σ) (N.permit x q σ w) (at r (N.below q σ)) (reindex k (N.below q σ))
  reindex (case′ a l r) σ = case′ (G.rebase a σ) (reindex l σ) (reindex r σ)
  reindex (case-true τ l r i) σ = case-true (comp τ σ) (reindex l σ) (reindex r σ) i
  reindex (case-false τ l r i) σ = case-false (comp τ σ) (reindex l σ) (reindex r σ) i

  select : ∀ {Γ x} → G.Formula Γ → Tree Γ x → Tree Γ x → Tree Γ x
  select (G.lit b) l r = G.choose b l r
  select (G.atom a) l r = case′ a l r
  select (G.if′ b u v) l r = select b (select u l r) (select v l r)

  at-result : ∀ {Γ} (a : Ty (names Γ)) (x : Key Γ) →
    a ≡ reply last → pull a (plug x) ≡ reply x
  at-result a x h = cong (λ b → pull b (plug x)) h
                 ∙ reply-pull last (plug x) ∙ cong reply (last-plug x)

  child : ∀ {Γ} (a : Ty (names Γ)) (q : Key Γ) →
    a ≡ reply last → pull a (lift-name (drop {a = reply q})) ≡ reply last
  child a q h = cong (λ b → pull b (lift-name drop)) h
              ∙ reply-pull last (lift-name drop) ∙ cong reply (last-lift drop)

  readAt : ∀ {Γ x a} → a ≡ reply last → Command Γ x a → Tree Γ x
  readAt {x = x} {a} h (ret t) = give (N.cast (at-result a x h) t)
  readAt {a = a} h (ask q w r c) = issue q w r (readAt (child a q h) c)
  readAt h (test b l r) = case′ b (readAt h l) (readAt h r)
  readAt h (yes σ l r i) = case-true σ (readAt h l) (readAt h r) i
  readAt h (no σ l r i) = case-false σ (readAt h l) (readAt h r) i

  emitAt : ∀ {Γ x} (a : Ty (names Γ)) → a ≡ reply last → Tree Γ x → Command Γ x a
  emitAt {x = x} a h (give v) = ret (N.cast (sym (at-result a x h)) v)
  emitAt a h (issue q w r k) = ask q w r (emitAt _ (child a q h) k)
  emitAt a h (case′ b l r) = test b (emitAt a h l) (emitAt a h r)
  emitAt a h (case-true σ l r i) = yes σ (emitAt a h l) (emitAt a h r) i
  emitAt a h (case-false σ l r i) = no σ (emitAt a h l) (emitAt a h r) i

  recover : ∀ {Γ x a} (h : a ≡ reply last) (c : Command Γ x a) → emitAt a h (readAt h c) ≡ c
  recover {x = x} {a} h (ret t) = cong ret (N.cast-back (at-result a x h) t)
  recover {a = a} h (ask q w r k) i = ask q w r (recover (child a q h) k i)
  recover h (test b l r) i = test b (recover h l i) (recover h r i)
  recover h (yes σ l r j) i = yes σ (recover h l i) (recover h r i) j
  recover h (no σ l r j) i = no σ (recover h l i) (recover h r i) j

  stable : ∀ {Γ x} (a : Ty (names Γ)) (h : a ≡ reply last) (n : Tree Γ x) →
    readAt h (emitAt a h n) ≡ n
  stable {x = x} a h (give v) = cong give (N.cast-back (sym (at-result a x h)) v)
  stable a h (issue q w r k) i = issue q w r (stable _ (child a q h) k i)
  stable a h (case′ b l r) i = case′ b (stable a h l i) (stable a h r i)
  stable a h (case-true σ l r j) i = case-true σ (stable a h l i) (stable a h r i) j
  stable a h (case-false σ l r j) i = case-false σ (stable a h l i) (stable a h r i) j
