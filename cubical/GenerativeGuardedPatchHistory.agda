{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedPatchHistory where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import GenerativeGuardedCertificate
open ReplayAlgebra
import GenerativeGuardedPatch as P

private
  absent-slot : ∀ {A} (enabled bit : Bool) (x y : Maybe Code) (read : Code → Reply A) →
    enabled ≡ false → read-slot enabled bit x read ≡ read-slot enabled bit y read
  absent-slot false _ _ _ _ _ = refl
  absent-slot true _ _ _ _ h = rec (false≢true (sym h))

  within-slot : ∀ {A} (enabled bit : Bool) (x y : Code) (read : Code → Reply A) →
    read x ≡ read y → read-slot enabled bit (just x) read ≡ read-slot enabled bit (just y) read
  within-slot false _ _ _ _ _ = refl
  within-slot true bit _ _ _ h = cong (mapReply (λ x _ → x) (in-case bit)) h

module History (Addr Cut Subject : Type) (live : Cut → Addr → Subject → Bool → Bool) where
  module C = GenerativeGuardedCertificate.At Addr Cut Subject live
  open C using (module S; module M; emit; reopen)

  -- A single receipt at the historic cut: the bit added by this edit
  -- was absent. The ancestors guarantee that the reported lens follows
  -- the query's own binders. They impose no conditions on its siblings.
  data Inactive (c : Cut) : ∀ {Ω} → S.Family Subject Ω → P.Lens → Type where
    low : ∀ {Ω m p} {body : S.Family Subject (S.result m ∷ Ω)} {r} →
      live c m p false ≡ false → Inactive c (S.each m p body) (P.lo r)
    high : ∀ {Ω m p} {body : S.Family Subject (S.result m ∷ Ω)} {l} →
      live c m p true ≡ false → Inactive c (S.each m p body) (P.hi l)
    left : ∀ {Ω} {a b : S.Family Subject Ω} {z r} →
      Inactive c a z → Inactive c (S.both a b) (P.west z r)
    right : ∀ {Ω} {a b : S.Family Subject Ω} {l z} →
      Inactive c b z → Inactive c (S.both a b) (P.east l z)
    chosen : ∀ {Ω m p} {body : S.Family Subject (S.result m ∷ Ω)} {bit z} →
      Inactive c body z → Inactive c (S.ask m p body) (P.picked bit z)
    below-low : ∀ {Ω m p} {body : S.Family Subject (S.result m ∷ Ω)} {z r} →
      Inactive c body z → Inactive c (S.each m p body) (P.in-lo z r)
    below-high : ∀ {Ω m p} {body : S.Family Subject (S.result m ∷ Ω)} {l z} →
      Inactive c body z → Inactive c (S.each m p body) (P.in-hi l z)

  invisible : ∀ {Ω} {f : S.Family Subject Ω} {z} (c : Cut) (ξ : M.Values Ω) (piece : Code) →
    Inactive c f z → reopen f c ξ (P.fill z piece) ≡ reopen f c ξ (P.old z)
  invisible c ξ x (low {m = m} {p} {b} {r} h) i =
    combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)})
      (absent-slot (live c m p false) false (just x) nothing (reopen b c (false , ξ)) h i)
      (read-slot (live c m p true) true r (reopen b c (true , ξ)))
  invisible c ξ x (high {m = m} {p} {b} {l} h) i =
    combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)})
      (read-slot (live c m p false) false l (reopen b c (false , ξ)))
      (absent-slot (live c m p true) true (just x) nothing (reopen b c (true , ξ)) h i)
  invisible c ξ x (left {b = b} {r = r} h) i = combine _,_
    (mapReply (λ t → t) in-left (invisible c ξ x h i))
    (mapReply (λ t → t) in-right (reopen b c ξ r))
  invisible c ξ x (right {a = a} {l = l} h) i = combine _,_
    (mapReply (λ t → t) in-left (reopen a c ξ l))
    (mapReply (λ t → t) in-right (invisible c ξ x h i))
  invisible c ξ x (chosen {m = m} {p} {bit = v} h) i = selected (live c m p v) v
    (λ g y → (v , g) , y) (invisible c (v , ξ) x h i)
  invisible c ξ x (below-low {m = m} {p} {b} {z} {r} h) i =
    combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)})
      (within-slot (live c m p false) false (P.fill z x) (P.old z) (reopen b c (false , ξ))
        (invisible c (false , ξ) x h) i)
      (read-slot (live c m p true) true r (reopen b c (true , ξ)))
  invisible c ξ x (below-high {m = m} {p} {b} {l} {z} h) i =
    combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)})
      (read-slot (live c m p false) false l (reopen b c (false , ξ)))
      (within-slot (live c m p true) true (P.fill z x) (P.old z) (reopen b c (true , ξ))
        (invisible c (true , ξ) x h) i)

  -- Whatever a different vat installs at the destination cut, replay at
  -- the originating cut yields the very same proof it originally stored.
  saved-proof : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω)
    (h : M.Holds f c ξ) (z : P.Lens) (piece : Code) →
    P.old z ≡ emit f c ξ h → Inactive c f z → reopen f c ξ (P.fill z piece) ≡ ok h
  saved-proof f c ξ h z piece archive absent =
    invisible c ξ piece absent ∙ cong (reopen f c ξ) archive ∙ C.round f c ξ h
