{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedCertificateRefinement where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import GenerativeGuardedCertificate
open ReplayAlgebra
import GenerativeGuardedPatch as P

-- An extension can populate empty slots at any depth. It retains the
-- selected bit and recurses under *both* the old and new live branches.
mutual
  data Extends : Code → Code → Type where
    keep : (c : Code) → Extends c c
    pair : ∀ {a a′ b b′} → Extends a a′ → Extends b b′ → Extends (split a b) (split a′ b′)
    choose : ∀ {a b} (v : Bool) → Extends a b → Extends (pick v a) (pick v b)
    arms : ∀ {l l′ r r′} → Slots l l′ → Slots r r′ → Extends (cases l r) (cases l′ r′)

  data Slots : Maybe Code → Maybe Code → Type where
    vacant : (next : Maybe Code) → Slots nothing next
    occupied : ∀ {a b} → Extends a b → Slots (just a) (just b)

same-slot : (p : Maybe Code) → Slots p p
same-slot nothing = vacant nothing
same-slot (just p) = occupied (keep p)

plug : (z : P.Lens) (piece : Code) → Extends (P.old z) (P.fill z piece)
plug (P.lo r) x = arms (vacant (just x)) (same-slot r)
plug (P.hi l) x = arms (same-slot l) (vacant (just x))
plug (P.west z r) x = pair (plug z x) (keep r)
plug (P.east l z) x = pair (keep l) (plug z x)
plug (P.picked v z) x = choose v (plug z x)
plug (P.in-lo z r) x = arms (occupied (plug z x)) (same-slot r)
plug (P.in-hi l z) x = arms (same-slot l) (occupied (plug z x))

mutual
  compose : ∀ {a b c} → Extends a b → Extends b c → Extends a c
  compose (keep _) g = g
  compose f (keep _) = f
  compose (pair f h) (pair g k) = pair (compose f g) (compose h k)
  compose (choose v f) (choose .v g) = choose v (compose f g)
  compose (arms f h) (arms g k) = arms (compose-slot f g) (compose-slot h k)

  compose-slot : ∀ {a b c} → Slots a b → Slots b c → Slots a c
  compose-slot (vacant _) _ = vacant _
  compose-slot (occupied f) (occupied g) = occupied (compose f g)

private
  Preserves : ∀ {A : Type} → Reply A → Reply A → Type
  Preserves (ok x) s = s ≡ ok x
  Preserves (blocked _) s = Unit

  idle : ∀ {A} (r : Reply A) → Preserves r r
  idle (ok _) = refl
  idle (blocked _) = tt

  display : ∀ {A : Type} → Reply A → Bool
  display (ok _) = true
  display (blocked _) = false

  success : ∀ {A} (r s : Reply A) → Preserves r s → ∀ h → r ≡ ok h → s ≡ ok h
  success (ok _) _ safe h original = safe ∙ original
  success (blocked _) _ _ _ original = rec (false≢true (cong display original))

  annotated : ∀ {A B} (f : A → B) tag (r s : Reply A) → Preserves r s →
    Preserves (mapReply f tag r) (mapReply f tag s)
  annotated f tag (ok _) s path = cong (mapReply f tag) path
  annotated f tag (blocked _) s _ = tt

  joined : ∀ {A B C} (f : A → B → C) (l l′ : Reply A) (r r′ : Reply B) →
    Preserves l l′ → Preserves r r′ → Preserves (combine f l r) (combine f l′ r′)
  joined f (ok _) l′ (ok _) r′ left right = cong₂ (combine f) left right
  joined f (ok _) l′ (blocked _) r′ _ _ = tt
  joined f (blocked _) l′ r r′ _ _ = tt

  picked : ∀ {A B} (active bit : Bool) (pack : (active ≡ true) → A → B) (r s : Reply A) →
    Preserves r s → Preserves (selected active bit pack r) (selected active bit pack s)
  picked false _ _ _ _ _ = tt
  picked true v pack = annotated (pack refl) (in-pick v)

module For (Addr Cut Subject : Type) (live : Cut → Addr → Subject → Bool → Bool) where
  module C = GenerativeGuardedCertificate.At Addr Cut Subject live
  open C using (module S; module M; reopen; emit)

  mutual
    preserve : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω) {a b} → Extends a b →
      Preserves (reopen f c ξ a) (reopen f c ξ b)
    preserve f c ξ (keep a) = idle (reopen f c ξ a)
    preserve (S.both f g) c ξ (pair {a} {a′} {b} {b′} l r) =
      joined _,_ _ _ _ _
        (annotated (λ u → u) in-left (reopen f c ξ a) (reopen f c ξ a′) (preserve f c ξ l))
        (annotated (λ u → u) in-right (reopen g c ξ b) (reopen g c ξ b′) (preserve g c ξ r))
    preserve (S.ask m p f) c ξ (choose {a} {b} v k) =
      picked (live c m p v) v (λ g w → (v , g) , w) (reopen f c (v , ξ) a) (reopen f c (v , ξ) b)
        (preserve f c (v , ξ) k)
    preserve (S.each m p f) c ξ (arms l r) =
      joined (handler {live c m p} {λ v → M.Holds f c (v , ξ)}) _ _ _ _
        (slot f c ξ (live c m p false) false l) (slot f c ξ (live c m p true) true r)
    preserve S.one _ _ (pair _ _) = tt
    preserve S.one _ _ (choose _ _) = tt
    preserve S.one _ _ (arms _ _) = tt
    preserve (S.same _ _) _ _ (pair _ _) = tt
    preserve (S.same _ _) _ _ (choose _ _) = tt
    preserve (S.same _ _) _ _ (arms _ _) = tt
    preserve (S.both _ _) _ _ (choose _ _) = tt
    preserve (S.both _ _) _ _ (arms _ _) = tt
    preserve (S.ask _ _ _) _ _ (pair _ _) = tt
    preserve (S.ask _ _ _) _ _ (arms _ _) = tt
    preserve (S.each _ _ _) _ _ (pair _ _) = tt
    preserve (S.each _ _ _) _ _ (choose _ _) = tt

    slot : ∀ {Ω a} (f : S.Family Subject (a ∷ Ω)) (c : Cut) (ξ : M.Values Ω) (active v : Bool)
      {old new} → Slots old new →
      Preserves (read-slot active v old (reopen f c (v , ξ))) (read-slot active v new (reopen f c (v , ξ)))
    slot f c ξ false v ext = refl
    slot f c ξ true v (vacant _) = tt
    slot f c ξ true v (occupied {a} {b} k) = annotated (λ x _ → x) (in-case v)
      (reopen f c (v , ξ) a) (reopen f c (v , ξ) b) (preserve f c (v , ξ) k)

  -- The result is the very proof originally obtained, even when that
  -- proof is a dependent function returning further existential choices.
  historical : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω)
    {a b} → Extends a b → (h : M.Holds f c ξ) → reopen f c ξ a ≡ ok h → reopen f c ξ b ≡ ok h
  historical f c ξ {a} {b} ext = success (reopen f c ξ a) (reopen f c ξ b) (preserve f c ξ ext)

  all-repairs : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω)
    (h : M.Holds f c ξ) (archive : Code) → Extends (emit f c ξ h) archive → reopen f c ξ archive ≡ ok h
  all-repairs f c ξ h archive ext = historical f c ξ ext h (C.round f c ξ h)
