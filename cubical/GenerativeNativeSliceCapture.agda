{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeSliceCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; rev)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotationMovement as MV
import GenerativeAnnotatedScope as C
import GenerativeAnnotatedRegraft as R
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as St
import GenerativeNativeCut as Cut
import GenerativeNativeImage as N
import GenerativeNativeClosureImage as High
import GenerativeNativeSliceImage as Small
import GenerativeWire as W
import GenerativeWireImage as I
import GenerativeWirePacket as Wire

-- Check every source declaration, every annotated operand and every
-- capture argument, even if that source slot is never used. Only then
-- inline into the ground target, keeping all annotations under binders.
module Load {im Δ decls args} (h : High.Capture im Δ decls args) where
  module H = High.Capture h
  σ = MV.slots H.map
  module M = R.Recheck (C.scope H.Src.scope) (C.scope H.target) H.Src.valid H.valid
    σ (MV.paid-fit (C.scope H.Src.scope) (C.scope H.target) H.map H.map-paid) H.Src.operands

  written = R.move σ H.Src.operands
  receipt = M.licensed (Wire.At.Opening.receipt H.Src.opening)

  module At = Small.Image H.target written H.target-formed receipt

module Table (facts : List Cut.Fact) (home : Bool) where
  private module Initial = Small.Table facts home

  opened : ∀ {im Δ decls args} (h : High.Capture im Δ decls args) →
    Q.Ground Δ → St.D.Env Δ → List Bool → List ℕ
  opened h = Initial.audited H.target written H.target-formed receipt
    where open Load h

  open-words : ∀ {Δ} (im : I.Image) (g : Q.Ground Δ) (decls : List W.RawForm)
    (args : List W.RawTerm) (values : List ℕ) (route : List Bool) → List ℕ
  open-words {Δ} im g decls args values route with High.open-capture im Δ decls args | N.read-world g (rev values)
  ... | yes h | just (N.world ρ) = opened h g ρ route
  ... | _ | _ = []
