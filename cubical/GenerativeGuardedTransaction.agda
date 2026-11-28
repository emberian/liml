{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedTransaction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import GenerativeGuardedCertificate
import GenerativeGuardedPatch as P
import GenerativeGuardedPatchCheck as Payment
import GenerativeGuardedCertificateRefinement as Growth

private
  remember : ∀ {ℓ} {A : Type ℓ} (a : A) → Σ[ x ∈ A ] a ≡ x
  remember a = a , refl

module For (Addr Cut Subject : Type) (live : Cut → Addr → Subject → Bool → Bool) where
  module C = GenerativeGuardedCertificate.At Addr Cut Subject live
  module Pay = Payment.At Addr Cut Subject live
  module Frames = Growth.For Addr Cut Subject live
  open C using (module S; module M; reopen)

  module Try {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω) (saved piece : Code) where
    record Admission : Type where
      field
        debt : Issue
        outstanding : reopen f c ξ saved ≡ blocked debt
        aperture : P.Found saved debt
        evidence : Pay.Warrant f c ξ (fst aperture) piece
      updated = P.fill (fst aperture) piece
      extends : Growth.Extends saved updated
      extends = subst (λ old → Growth.Extends old updated) (fst (snd aperture)) (Growth.plug (fst aperture) piece)

      -- The same repaired object answers every earlier query at which
      -- its saved predecessor produced a witness, with that very proof.
      replays : (other : Cut) (env : M.Values Ω) (h : M.Holds f other env) →
        reopen f other env saved ≡ ok h → reopen f other env updated ≡ ok h
      replays other env = Frames.historical f other env extends

    data Result : Type where
      already : (w : M.Holds f c ξ) → reopen f c ξ saved ≡ ok w → Result
      refused : (e : Issue) → reopen f c ξ saved ≡ blocked e → P.find saved e ≡ nothing → Result
      bad-piece : (e : Issue) (z : P.Found saved e) (why : Issue) →
        Pay.verify f c ξ (fst z) piece ≡ blocked why → Result
      inserted : Admission → Result

    perform : Result
    perform with remember (reopen f c ξ saved)
    ... | ok w , old = already w old
    ... | blocked e , old with remember (P.find saved e)
    ...   | nothing , q = refused e old q
    ...   | just z , _ with remember (Pay.verify f c ξ (fst z) piece)
    ...     | blocked why , q = bad-piece e z why q
    ...     | ok evidence , _ = inserted record
      { debt = e ; outstanding = old ; aperture = z ; evidence = evidence }
