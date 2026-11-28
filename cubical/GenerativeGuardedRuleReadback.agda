{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedRuleReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationArchive as A
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyWireSubject as Raw
import GenerativeGuardedFamilyWireReadback as Checked
import GenerativeGuardedRuleComposition as Compose

private
  witness : {X : Type} → Dec X → X → X
  witness (yes h) _ = h
  witness (no bad) present = rec (bad present)

module Model {ℓ} (sig : Source.Signature) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Base = Checked.Model sig K T Answers using (module M; module At; module Meaning)
  private module M = Base.M using (module W; module D)

  module Readback {Γ} (s : G.Tel Γ) (V : G.Valid s) (ρ : M.D.Env Γ) (η : M.W.WEnv s ρ) where
    module R = Raw.At s
    module W = Raw.Written {s = s}
    private module C = Base.At s V ρ η using (realize; normalized; returned)

    RawReceipts = (p : S.Operand s) → R.Opening (W.packet p)

    module RawAt (openings : RawReceipts) where
      reopened : S.Operand s → S.Operand s
      reopened p = R.reopen V (openings p)

      module RawRule = Compose.Action sig reopened C.realize C.realize (λ p → C.returned p (openings p))
        using (compose; module Installed)

      module RawInstalled {left right : Base.Meaning.Registry} (tables : left ≡ right) =
        RawRule.Installed K tables using (execute)

      NormalReceipts = (p : S.Operand s) → A.At.InputOK s (R.normal (openings p))

      module NormalAt (receipts : NormalReceipts) where
        restored : S.Operand s → S.Operand s
        restored p = A.At.openInput s (R.normal (openings p)) (receipts p)

        -- The path retains the grant's actual inhabitant. It covers a
        -- receipt obtained by checking the raw annotation, followed by a
        -- separately reconstructed derivation for the normalized ticket.
        subject : (p : S.Operand s) → C.realize (restored p) ≡ C.realize p
        subject p = C.normalized (reopened p) (receipts p) ∙ C.returned p (openings p)

        module Rule = Compose.Action sig restored C.realize C.realize subject using (compose; module Installed)

        module Installed {left right : Base.Meaning.Registry} (tables : left ≡ right) =
          Rule.Installed K tables using (execute)

      checked-normal : NormalReceipts
      checked-normal p = witness (A.At.checkInput s V (R.normal (openings p))) (R.normal-admits V (openings p))

    checked-raw : RawReceipts
    checked-raw p = witness (R.receive V (W.packet p)) (W.admits p)

    module Received = RawAt checked-raw
    module Normalized = Received.NormalAt Received.checked-normal
