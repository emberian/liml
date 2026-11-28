{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ResidentProtocol as RP

-- An operation declares which cut a reply licenses, and which law an
-- implementation has to establish when its resident finishes elsewhere.
record Operation {ℓ : Level} (W : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    Arg : W → Type ℓ
    Reply : (w : W) → Arg w → Type ℓ
    next : (w : W) (a : Arg w) → Reply w a → W
    Law : (w : W) (a : Arg w) (r : Reply w a) (z : W) → next w a r ≡ z → Type ℓ

atEnd : ∀ {ℓ} {W : Type ℓ} (o : Operation W) (w : W) (a : Operation.Arg o w) (z : W) → Type ℓ
atEnd o w a z = Σ[ r ∈ Operation.Reply o w a ] Σ[ p ∈ Operation.next o w a r ≡ z ]
                Operation.Law o w a r z p

View : ∀ {ℓ} {W : Type ℓ} (o : Operation W) (w : W) → Operation.Arg o w → Type ℓ
View {W = W} o w a = Σ W (atEnd o w a)

Extend : ∀ {ℓ} (S : RP.Signature ℓ ℓ ℓ) → Operation (RP.Signature.World S) → RP.Signature ℓ ℓ ℓ
RP.Signature.World (Extend S o) = RP.Signature.World S
RP.Signature.Command (Extend S o) w = RP.Signature.Command S w ⊎ Operation.Arg o w
RP.Signature.Answer (Extend S o) w (inl k) = RP.Signature.Answer S w k
RP.Signature.Answer (Extend S o) w (inr a) = View o w a
RP.Signature.next (Extend S o) w (inl k) = RP.Signature.next S w k
RP.Signature.next (Extend S o) w (inr a) = λ v → Operation.next o w a (fst (snd v))

module One {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ) (o : Operation (RP.Signature.World S)) where
  module P = RP.Protocol S
  module E = RP.Protocol (Extend S o)

  Method : Type ℓ
  Method = (w : P.World) (a : Operation.Arg o w) → P.Program (atEnd o w a) w

  private variable
    i j : Level
    A : P.World → Type i
    B : P.World → Type j
    w : P.World

  weaken : P.Program A w → E.Program A w
  weaken (P.ret v) = E.ret v
  weaken (P.call k f) = E.call (inl k) (λ r → weaken (f r))

  -- Installing a definition consumes a checked method for all admissible
  -- calls. The endpoint, clock and law are supplied by this particular
  -- execution of the method. The client sees them before it continues.
  close : Method → E.Program A w → P.Program A w
  close m (E.ret v) = P.ret v
  close m (E.call (inl k) f) = P.call k (λ r → close m (f r))
  close {w = w} m (E.call (inr a) f) = P.bind (m w a)
    (λ z rr → P.move (fst (snd rr)) (close m (f (z , rr))))

  close-fresh : (m : Method) (w : P.World) (a : Operation.Arg o w)
    (k : (r : View o w a) → E.Program A (E.next w (inr a) r)) →
    close m (E.call (inr a) k) ≡
    P.bind (m w a) (λ z rr → P.move (fst (snd rr)) (close m (k (z , rr))))
  close-fresh m w a k = refl

  close-weaken : (m : Method) (t : P.Program A w) → close m (weaken t) ≡ t
  close-weaken m (P.ret t) = refl
  close-weaken m (P.call k f) i = P.call k (λ r → close-weaken m (f r) i)

  -- Substitution of a world-indexed continuation commutes with the path
  -- by which its pending program arrived at the actual end of a method.
  move-bind : ∀ {x y} (p : x ≡ y) (t : P.Program A x) (k : (z : P.World) → A z → P.Program B z) →
    P.move p (P.bind t k) ≡ P.bind (P.move p t) k
  move-bind {A = A} {B = B} {x = x} p t k =
    J (λ y p → P.move p (P.bind t k) ≡ P.bind (P.move p t) k)
      (substRefl {B = P.Program B} (P.bind t k) ∙
       cong (λ u → P.bind u k) (sym (substRefl {B = P.Program A} t))) p

  close-bind : (m : Method) (t : E.Program A w) (k : (z : P.World) → A z → E.Program B z) →
    close m (E.bind t k) ≡ P.bind (close m t) (λ z r → close m (k z r))
  close-bind m (E.ret t) k = refl
  close-bind m (E.call (inl u) f) k i = P.call u (λ v → close-bind m (f v) k i)
  close-bind {w = w} m (E.call (inr a) f) k =
    cong (P.bind (m w a)) (funExt λ z → funExt λ rr →
      cong (P.move (fst (snd rr))) (close-bind m (f (z , rr)) k) ∙
      move-bind (fst (snd rr)) (close m (f (z , rr))) (λ y h → close m (k y h))) ∙
    sym (P.bind-assoc (m w a) _ _)

  -- These three equations specify installation on every typed open client.
  -- In particular the fresh law ranges over every continuation and the
  -- entire target program, including its still-intervenable requests.
  module Characterization {i} (A : P.World → Type i) (m : Method)
    (execute : ∀ {w} → E.Program A w → P.Program A w)
    (returns : ∀ {w} (v : A w) → execute (E.ret v) ≡ P.ret v)
    (inherited : ∀ {w} (u : P.Command w) (f : (v : P.Answer w u) → E.Program A (P.next w u v)) →
      execute (E.call (inl u) f) ≡ P.call u (λ v → execute (f v)))
    (fresh : ∀ {w} (a : Operation.Arg o w)
      (f : (v : View o w a) → E.Program A (E.next w (inr a) v)) →
      execute (E.call (inr a) f) ≡
      P.bind (m w a) (λ z rr → P.move (fst (snd rr)) (execute (f (z , rr))))) where

    unique : ∀ {w} (t : E.Program A w) → execute t ≡ close m t
    unique (E.ret v) = returns v
    unique (E.call (inl u) f) = inherited u f ∙ cong (P.call u) (funExt (λ r → unique (f r)))
    unique {w} (E.call (inr a) f) = fresh a f ∙ cong (P.bind (m w a))
      (funExt λ z → funExt λ rr → cong (P.move (fst (snd rr))) (unique (f (z , rr))))
