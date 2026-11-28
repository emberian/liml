{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAuthoredStoredReceipt where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeGroundSelectors as Q
import GenerativePaidConversion
import GenerativeAuthoredStoredReceiptCore

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  private module Core = GenerativeAuthoredStoredReceiptCore.Model K Ticket Answers using (module E; module Stored; raw; compare-stored)
  private module Law = GenerativePaidConversion.Model K Ticket Answers using (agreement)
  open Core public using (module E; module Stored; raw)
  abstract
    authored-stored : ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) {k u}
      (d : G.Has T (G.reply k) u) (γ : E.I.World (E.worlds T)) →
      (E.I.D.eval k (raw T γ) , E.I.D.eval u (raw T γ) , fst (E.authored V d) γ) ≡
      Stored.stored g T γ (Q.ticket-slot g u)
    authored-stored = Core.compare-stored Law.agreement
