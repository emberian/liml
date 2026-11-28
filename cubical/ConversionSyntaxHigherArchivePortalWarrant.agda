{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortalWarrant where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; _+_; _-_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt*)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxHigherArchivePortalClock as Portal
import ConversionSyntaxReflected as Source
import ConversionSyntaxReplayClock as Clock

open Portal using (module Old; module New)

module Installed (seed n : ℤ) where
  open Portal.Installed seed n using
    (old; grown; instrument; crossed; picked; archive; carried; module P; module Replay; module Pair)
  module D = Clock.Changed.D seed n using (handoff)

  -- Read a warrant from the *next* operation after reopening a compiled
  -- image. Inspecting the recorded replies alone does not read this value.
  next : New.Running (New.result grown) → Maybe Clock.Grown.Event
  next (_ , New.Tree.ret _) = nothing
  next (x , New.Tree.call (Clock.Grown.R.travel y p) _) = just (Clock.Grown.travel x y p)
  next (_ , New.Tree.call (Clock.Grown.R.query tag (q , w , route)) _) = just (Clock.Grown.submit tag q w)

  editor : Clock.Clock.E.Grown Circle.base → Maybe Clock.Grown.Event
  editor w = just (Clock.Grown.submit Source.editor Circle.base w)

  reload : New.Snapshot grown 2 → New.Running (New.result grown)
  reload b = New.open-image (New.pack grown 2 refl b)

  reload-prefix : (b : New.Snapshot grown 2) →
    reload b ≡ New.Cut.after 2 (New.program grown) (New.Snapshot.prefix b)
  reload-prefix b = New.authentic (New.pack grown 2 refl b)
    ∙ substRefl {B = New.Running} (New.Cut.after 2 (New.program grown) (New.Snapshot.prefix b))

  abstract
    inspect-prefix : (b : New.Snapshot grown 2) (β : New.Receipt grown 2) → New.Snapshot.prefix b ≡ β →
      next (reload b) ≡ next (New.Cut.after 2 (New.program grown) β)
    inspect-prefix b β p = cong next (reload-prefix b)
      ∙ cong (λ r → next (New.Cut.after 2 (New.program grown) r)) p

    inherited-warrant : (v : ℤ) → next (New.Cut.after 2 (New.program grown) (crossed (inl v))) ≡
      editor (inl (v + n))
    inherited-warrant v = cong editor (D.handoff (inl v) ∙ Clock.Clock.old-winding n v)

    fresh-warrant : (v : ℤ) → next (New.Cut.after 2 (New.program grown) (crossed (inr v))) ≡
      editor (inr (v - n))
    fresh-warrant v = cong editor (D.handoff (inr v) ∙ Clock.Clock.fresh-winding n v)

  inherited-editor : (v : ℤ) → next (reload (Replay.grow (archive v))) ≡ editor (inl (v + n))
  inherited-editor v = inspect-prefix (Replay.grow (archive v)) (crossed (inl v)) (carried v)
    ∙ inherited-warrant v

  fresh : ℤ → New.Snapshot grown 2
  fresh v = New.take grown 2 (crossed (inr v))

  fresh-editor : (v : ℤ) → next (reload (fresh v)) ≡ editor (inr (v - n))
  fresh-editor v = inspect-prefix (fresh v) (crossed (inr v)) refl ∙ fresh-warrant v

  no-predecessor : (v : ℤ) (a : Old.Snapshot old 2) → Pair.Graft a (fresh v) → ⊥
  no-predecessor v a h = Clock.Clock.E.fresh-has-no-predecessor {x = Circle.base} refl
    (fst (Old.Snapshot.prefix a)) v (fst (Pair.matched {a = a} {b = fresh v} h))

