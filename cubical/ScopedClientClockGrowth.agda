{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientClockGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true; _and_; _or_; and-identityʳ; and-zeroʳ; or-identityʳ)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import ReplyUniverse using (Fact; fact; address)
import NativeReplyWinding as History
import ReplyUniverseProjection as Cut
import ScopedClientGround as Ground
import ScopedClientClockPolicy as Policy

-- Observe only whether a single fixed numeric answer can actually complete
-- the independent client. The inherited event tape and its two witnessed
-- field reads stay fixed. Recipients can add one grant to the original cut.
row : ℤ → Fact
row (pos n) = fact 13 n 89
row (negsuc n) = fact 14 n 89

enlarge : ℤ → List Fact
enlarge z = row z ∷ History.table

accepted : List Fact → ℤ → Bool
accepted fs (pos n) = Cut.member 13 n 89 fs
accepted fs (negsuc n) = Cut.member 14 n 89 fs

private
  equal : ℤ → ℤ → Bool
  equal (pos n) (pos m) = n == m
  equal (negsuc n) (negsuc m) = n == m
  equal _ _ = false

  reflex : ∀ n → (n == n) ≡ true
  reflex zero = refl
  reflex (suc n) = reflex n

  decode : ∀ n m → (n == m) ≡ true → n ≡ m
  decode zero zero _ = refl
  decode zero (suc _) eq = rec (false≢true eq)
  decode (suc _) zero eq = rec (false≢true eq)
  decode (suc n) (suc m) eq = cong suc (decode n m eq)

  read-equal : ∀ z u → equal z u ≡ true → z ≡ u
  read-equal (pos n) (pos m) eq = cong pos (decode n m eq)
  read-equal (negsuc n) (negsuc m) eq = cong negsuc (decode n m eq)
  read-equal (pos _) (negsuc _) eq = rec (false≢true eq)
  read-equal (negsuc _) (pos _) eq = rec (false≢true eq)

  unchanged : ∀ z → accepted History.table z ≡ false
  unchanged (pos n) = cong (_or false) (and-zeroʳ (n == 50))
  unchanged (negsuc n) = refl

  tested : ∀ z u → accepted (enlarge u) z ≡ equal z u
  tested (pos n) (pos m) =
    cong₂ _or_ (and-identityʳ (n == m)) (unchanged (pos n)) ∙ or-identityʳ (n == m)
  tested (negsuc n) (negsuc m) = or-identityʳ ((n == m) and true) ∙ and-identityʳ (n == m)
  tested (pos n) (negsuc m) = unchanged (pos n)
  tested (negsuc n) (pos m) = refl

  admitted-own : ∀ z → accepted (enlarge z) z ≡ true
  admitted-own (pos n) = tested (pos n) (pos n) ∙ reflex n
  admitted-own (negsuc n) = tested (negsuc n) (negsuc n) ∙ reflex n

module At (fs : List Fact) where
  module S = Ground.Scope (Cut.Allowed fs) History.Fixed (λ _ → ℤ) (λ _ → History.address-of)
  module M = S.M
  run : Policy.Provider → ℤ → M.P.Program S.Out []
  run f z = S.run (Policy.select f) [] (Policy.sample z)

  Paid : Policy.Provider → ℤ → Type
  Paid f z = Σ[ ρ ∈ M.P.Play (run f z) ] M.P.value (run f z) ρ ≡ 89

  private
    cert : (z : ℤ) → M.C.Evidence (address (History.address-of z) []) 89 ≡ (accepted fs z ≡ true)
    cert (pos n) = refl
    cert (negsuc n) = refl

    module Ticket (f : Policy.Provider) (z : ℤ) where
      old = S.resolved (Policy.select f) [] (Policy.sample z)

      completion : (p : M.P.Program S.Out []) → Type
      completion p = Σ[ ρ ∈ M.P.Play p ] M.P.value p ρ ≡ 89

      shape : run f z ≡ old
      shape = S.whole-run (Policy.select f) [] (Policy.sample z)

      line : M.C.Evidence (address (History.address-of (Policy.select f (Policy.sample z))) []) 89 ≡
        (accepted fs (f z) ≡ true)
      line = cert (Policy.select f (Policy.sample z)) ∙
        cong (λ i → accepted fs (f i) ≡ true) (History.reads z)

      lower-ticket : completion old → accepted fs (f z) ≡ true
      lower-ticket (((n , grant) , _) , actual) =
        transport line (subst (M.C.Evidence (address (History.address-of (Policy.select f (Policy.sample z))) [])) actual grant)

      raise-ticket : accepted fs (f z) ≡ true → completion old
      raise-ticket grant = ((89 , transport (sym line) grant) , tt*) , refl

  grant : ∀ f z → Paid f z → accepted fs (f z) ≡ true
  grant f z p = Ticket.lower-ticket f z (subst (Ticket.completion f z) (Ticket.shape f z) p)

  pay : ∀ f z → accepted fs (f z) ≡ true → Paid f z
  pay f z h = subst (Ticket.completion f z) (sym (Ticket.shape f z)) (Ticket.raise-ticket f z h)

-- On the unextended cut all policies agree at candidate 89. Exposing the
-- old table plus a single gift separates every unequal pair of outputs.
before : ∀ f z → At.Paid History.table f z → ⊥
before f z p = false≢true (sym (unchanged (f z)) ∙ At.grant History.table f z p)

one-gift : ∀ f g z → (f z ≡ g z → ⊥) →
  At.Paid (enlarge (f z)) f z × (At.Paid (enlarge (f z)) g z → ⊥)
one-gift f g z different = At.pay (enlarge (f z)) f z (admitted-own (f z)) ,
  λ p → different (sym (read-equal (g z) (f z)
    (sym (tested (g z) (f z)) ∙ At.grant (enlarge (f z)) g z p)))

-- One direction of successful execution at all these extensions already
-- forces the two signed policies equal. Conversely, equal policies agree
-- at every receiving cut by dependent substitution.
complete : ∀ f g → ((u z : ℤ) → At.Paid (enlarge u) f z → At.Paid (enlarge u) g z) → f ≡ g
complete f g sends = funExt λ z →
  sym (read-equal (g z) (f z) (sym (tested (g z) (f z)) ∙ At.grant (enlarge (f z)) g z
    (sends (f z) z (At.pay (enlarge (f z)) f z (admitted-own (f z))))))

sound : ∀ {f g} → f ≡ g → (fs : List Fact) (z : ℤ) → At.Paid fs f z → At.Paid fs g z
sound same fs z = subst (λ f → At.Paid fs f z) same
