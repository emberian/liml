{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalClock where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int using (ℤ; _+_; _-_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt*)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxHigher
import ConversionSyntaxHigherArchive as Archive
import ConversionSyntaxHigherArchivePortal as Portal
import ConversionSyntaxReplayClock as Clock

module H = ConversionSyntaxHigher.Over Unit (λ _ _ → Unit) using (Pg; quoteᵒ)
module Old = Archive.Over.At Unit (λ _ _ → Unit) Clock.Clock.Old using
  (Prompt; launch; result; program; Receipt; Snapshot; module Snapshot; take; Running; pack; authentic; module Cut)
module New = Archive.Over.At Unit (λ _ _ → Unit) Clock.Clock.E.R using
  (Prompt; launch; result; program; Receipt; Snapshot; module Snapshot; take; Running; pack; authentic;
   open-image; module Cut; module Tree)
module T = ConversionSyntaxHigher.Over.T Unit (λ _ _ → Unit) using (Term; app; con; var; lam)
module L = ConversionSyntaxHigher.Over.L Unit (λ _ _ → Unit) using (ε; top)

Job = H.Pg Clock.Γ Clock.here Clock.result

-- The same closed higher-order source gives its caller the resident that
-- asks for an instrument ticket, crosses the clock, then submits an editor.
request : ℤ → T.Term L.ε Job
request n = T.app (T.lam (T.app (T.var L.top) (T.con (H.quoteᵒ (Clock.resident n)))))
  (T.lam (T.var L.top))

module Installed (seed n : ℤ) where
  module K = Clock.Changed seed n using (env-evidence)
  module Transfer = Clock.Changed.Transfer seed n using (comparison; replay-prefix)
  module Prefix = Clock.Changed.Transfer.Prefix seed n using (PrefixR)
  old : Old.Prompt
  old = Old.launch (request n) (Clock.Old.env seed)
  grown : New.Prompt
  grown = New.launch (request n) (Clock.Grown.env (inl seed))

  values : ∀ {x y} → x ≡ y → Old.result old x → New.result grown y → Type₀
  values = Clock.Replay.Rel.Old.resultR Clock.result
    {Clock.Old.env seed} {Clock.Grown.env (inl seed)} K.env-evidence
  module Pair = Portal.Over.Models.Family.Compared.At.Q Unit (λ _ _ → Unit)
    Clock.Clock.Old Clock.Clock.E.R old grown Clock.Replay.Rel.bridge values Transfer.comparison 2
    using (Graft; matched)
  module P = Portal.Over.Models.Family.Compared.At.Forward Unit (λ _ _ → Unit)
    Clock.Clock.Old Clock.Clock.E.R old grown Clock.Replay.Rel.bridge values Transfer.comparison 2
    Clock.Replay.forward using
    (Closed; NewRunning; OldRunning; regraft; relay; record-old; record-new; resume-new; eval;
     recover; return-to-origin; module Eval; module T; module L; module Growth)
  module Replay = P.Growth using (grow; grows)

  instrument : ℤ → Old.Receipt old 2
  instrument v = v , tt* , tt*
  crossed : Clock.Clock.E.Grown Circle.base → New.Receipt grown 2
  crossed v = v , tt* , tt*

  picked : (v : ℤ) → Prefix.PrefixR 2 Transfer.comparison (instrument v) (crossed (inl v))
  picked v = refl , tt* , tt*

  archive : ℤ → Old.Snapshot old 2
  archive v = Old.take old 2 (instrument v)

  carried : (v : ℤ) → New.Snapshot.prefix (Replay.grow (archive v)) ≡ crossed (inl v)
  carried v = cong fst (Transfer.replay-prefix 2 (instrument v) .snd (_ , picked v))

