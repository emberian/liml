{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; _∙ₑ_; idEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Empty as Empty using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import ResidentProtocol as RP
import HandlerFrontier

-- An experiment can inspect a pending command even if no reply exists.
-- It can also supply a reply in exactly the advertised command's fiber.
-- A single experiment has finite depth; the family covers unbounded trees.
module For {w c r} (S : RP.Signature w c r) {a} (A : RP.Signature.World S → Type a) where
  module P = RP.Protocol S
  module C = HandlerFrontier.Checkpoints S
  open RP.Signature S
  level = ℓ-max w (ℓ-max c (ℓ-max r a))

  data Probe (x : World) : Type level where
    returns : A x → Probe x
    waiting : Command x → Probe x
    offer : (o : Command x) (v : Answer x o) → Probe (next x o v) → Probe x

  Continuation : (x : World) → Command x → Type level
  Continuation x o = (v : Answer x o) → P.Program A (next x o v)

  Match : ∀ {x} → P.Program A x → Probe x → Type (ℓ-max c a)
  Match (P.ret b) (returns z) = Lift {j = c} (b ≡ z)
  Match (P.ret _) (waiting _) = ⊥*
  Match (P.ret _) (offer _ _ _) = ⊥*
  Match (P.call _ _) (returns _) = ⊥*
  Match (P.call h k) (waiting o) = Lift {j = a} (h ≡ o)
  Match {x} (P.call h k) (offer o v t) =
    Σ[ e ∈ h ≡ o ] Match (subst (Continuation x) e k v) t

  -- Reply types and residual worlds may have higher paths. Discreteness
  -- of command paths makes supplying a specified reply unambiguous.
  SetCommands = (x : World) → isSet (Command x)

  advance : SetCommands → ∀ {x} (o : Command x) (k : Continuation x o)
            (v : Answer x o) (t : Probe (next x o v)) →
            Match (P.call o k) (offer o v t) ≃ Match (k v) t
  advance setC {x} o k v t =
    Σ-contractFst (refl , setC x o o refl) ∙ₑ
    pathToEquiv (cong (λ h → Match (h v) t) (substRefl {B = Continuation x} k))

  Preserves : ∀ {x} (p q : P.Program A x) → Type level
  Preserves p q = (t : Probe _) → Match p t → Match q t

  sound : ∀ {x} {p q : P.Program A x} → p ≡ q → Preserves p q
  sound eq t = subst (λ h → Match h t) eq

  -- A pending-command assertion aligns the heads. Testing one offered
  -- reply at a time then recovers the dependent continuation extensionally.
  complete : SetCommands → ∀ {x} (p q : P.Program A x) → Preserves p q → p ≡ q
  complete setC (P.ret u) (P.ret v) incl = cong P.ret (sym (lower (incl (returns u) (lift refl))))
  complete setC (P.ret u) (P.call o k) incl = Empty.rec (lower (incl (returns u) (lift refl)))
  complete setC (P.call o k) (P.ret v) incl = Empty.rec (lower (incl (waiting o) (lift refl)))
  complete setC {x} (P.call o k) (P.call d l) incl = align d head l incl
    where
    head : o ≡ d
    head = sym (lower (incl (waiting o) (lift refl)))

    align : (d : Command x) → o ≡ d → (l : Continuation x d) →
            Preserves (P.call o k) (P.call d l) → P.call o k ≡ P.call d l
    align d = J (λ d _ → (l : Continuation x d) → Preserves (P.call o k) (P.call d l) →
                       P.call o k ≡ P.call d l)
      (λ l cmp → cong (P.call o) (funExt (λ v → complete setC (k v) (l v) λ t h →
        advance setC o l v t .fst (cmp (offer o v t) (invEq (advance setC o k v t) h)))))

  -- An archived handler checkpoint compiles to exactly the reply offers
  -- that reach it. Sampling stops early when the particular program returns.
  at-prefix : ∀ {x} (n : ℕ) (p : P.Program A x) (s : C.Trace n p) →
              Probe (fst (C.after n p s)) → Probe x
  at-prefix zero p _ t = t
  at-prefix (suc n) (P.ret _) _ t = t
  at-prefix (suc n) (P.call o k) (v , s) t = offer o v (at-prefix n (k v) s t)

  match-prefix : SetCommands → ∀ {x} (n : ℕ) (p : P.Program A x) (s : C.Trace n p)
                 (t : Probe (fst (C.after n p s))) →
                 Match p (at-prefix n p s t) ≃ Match (snd (C.after n p s)) t
  match-prefix setC zero p _ t = idEquiv _
  match-prefix setC (suc n) (P.ret _) _ t = idEquiv _
  match-prefix setC (suc n) (P.call o k) (v , s) t =
    advance setC o k v (at-prefix n (k v) s t) ∙ₑ match-prefix setC n (k v) s t
