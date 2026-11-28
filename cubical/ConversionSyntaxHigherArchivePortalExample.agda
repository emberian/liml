{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; _+_; _-_)
open import Cubical.Data.Maybe.Base using (Maybe; just)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigherArchivePortalClock as Portal
import ConversionSyntaxHigherArchivePortalWarrant as Warrant
import ConversionSyntaxReplayClock as Clock

open Portal using (module Old; module New)

module Installed (seed n : ℤ) where
  open Portal.Installed seed n using
    (old; grown; archive; crossed; instrument; picked; module P; module Replay)
  open Warrant.Installed seed n using (next; editor; reload; inherited-editor; fresh; fresh-editor)

  -- The closed continuation receives the reloaded run as its argument.
  -- Its next editor uses the transported instrument reply as its warrant.
  outbound : ℤ → P.Closed P.NewRunning
  outbound v = P.T.app (P.T.app (P.relay {A = P.NewRunning}) (P.record-old (instrument v)))
    (P.T.lam {A = P.NewRunning} (P.T.var P.L.top))

  outbound-reload : (v : ℤ) → lower (lower (P.eval (outbound v))) ≡ reload (Replay.grow (archive v))
  outbound-reload v = refl

  outbound-editor : (v : ℤ) → next (lower (lower (P.eval (outbound v)))) ≡ editor (inl (v + n))
  outbound-editor v = cong next (outbound-reload v) ∙ inherited-editor v

  native : ℤ → P.Closed P.NewRunning
  native v = P.resume-new (P.record-new (crossed (inr v)))

  native-reload : (v : ℤ) → lower (lower (P.eval (native v))) ≡ reload (fresh v)
  native-reload v = refl

  native-editor : (v : ℤ) → next (lower (lower (P.eval (native v)))) ≡ editor (inr (v - n))
  native-editor v = cong next (native-reload v) ∙ fresh-editor v

  -- A tagged inherited reply admits the reverse trip. Its prefix witness
  -- reconstructs the earlier source machine, which the λ then reopens.
  inbound : ℤ → P.Closed P.OldRunning
  inbound v = P.T.app (P.T.app (P.return-to-origin {A = P.OldRunning})
    (P.recover (New.take grown 2 (crossed (inl v))) (instrument v , picked v)))
    (P.T.lam {A = P.OldRunning} (P.T.var P.L.top))

  inbound-reloads : (v : ℤ) → lower (lower (P.eval (inbound v))) ≡
    Old.Cut.after 2 (Old.program old) (instrument v)
  inbound-reloads v = Old.authentic (Old.pack old 2 refl (archive v))
    ∙ substRefl {B = Old.Running} (Old.Cut.after 2 (Old.program old) (instrument v))

  fresh-tag : Maybe Clock.Grown.Event → Bool
  fresh-tag (just (Clock.Grown.submit _ _ (inr _))) = true
  fresh-tag _ = false

  mark : P.Closed P.NewRunning → Bool
  mark t = fresh-tag (next (lower (lower (P.eval t))))

  abstract
    mark-invariant : {s t : P.Closed P.NewRunning} → s P.T.≈ t → mark s ≡ mark t
    mark-invariant {s} {t} e = cong (λ r → fresh-tag (next (lower (lower r))))
      (P.Eval.invariant {t = s} {u = t} e tt*)

  distinguish : (v u : ℤ) → outbound v P.T.≈ native u → ⊥
  distinguish v u e = false≢true (sym (cong fresh-tag (outbound-editor v))
    ∙ mark-invariant {outbound v} {native u} e
    ∙ cong fresh-tag (native-editor u))
