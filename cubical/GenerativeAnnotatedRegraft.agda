{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as E
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as M
import GenerativeAnnotatedMap as Map
import GenerativeAnnotatedRequest as A
import GenerativeRequestGate as Gate
import GenerativeWireRequest as Wire

private variable
  Γ Δ : L.Ctx
  a : L.Ty

open import GenerativeAnnotatedRequestAction public using (move)

private
  preserves : (σ : Tr.Sub Γ Δ) (T : G.Tel Γ) (U : G.Tel Δ) → M.Substitution.Fit σ T U →
    (e : N.ExprCode Γ a) (F : G.Ty Γ a) → A.Fits T F e → A.Fits U (G.subTy (Tr.erase σ) F) (Tr.Move.expr σ e)
  preserves σ T U h e F (checked , eq) = fst z , E.eq-trans (snd z) (E.sub-eq (Tr.erase σ) eq)
    where z = M.Move.expr σ T U h e checked

module Recheck {Γ Δ} (T : G.Tel Γ) (U : G.Tel Δ) (v : G.Valid T) (w : G.Valid U)
  (σ : Tr.Sub Γ Δ) (fit : M.Substitution.Fit σ T U) (d : A.Operands Γ) where
  open A.Operands d
  module Before = A.At T v d
  module After = A.At U w (move σ d)

  -- Both the originating and receiving binders are determined by the exact
  -- written key program after substitution. Only its erasure is compared.
  key-family : G.reply (N.term (Tr.Move.expr σ key)) G.≅ G.subTy (Tr.erase σ) (G.reply (N.term key))
  key-family = E.eq-path (cong G.reply (Tr.Erases.expr-erases σ key))

  next-fit : M.Substitution.Fit (Tr.lift σ) Before.Next After.Next
  next-fit = M.lift-fit σ T U fit key-family

  destination-family : G.reply (N.term (Tr.Move.expr (Tr.lift σ) destination)) G.≅
    G.subTy (Tr.erase (Tr.lift σ)) (G.reply (N.term destination))
  destination-family = E.eq-path (cong G.reply (Tr.Erases.expr-erases (Tr.lift σ) destination))

  key-ok : Before.KeyOK → After.KeyOK
  key-ok = preserves σ T U fit key G.name

  permit-ok : Before.WarrantOK → After.WarrantOK
  permit-ok q = fst z , E.eq-trans (snd z) (E.eq-sym key-family)
    where z = preserves σ T U fit permit (G.reply (N.term key)) q

  destination-ok : Before.DestinationOK → After.DestinationOK
  destination-ok = preserves (Tr.lift σ) Before.Next After.Next next-fit destination G.name

  callback-ok : Before.CallbackOK → After.CallbackOK
  callback-ok q = fst z , E.eq-trans (snd z) (E.eq-sym destination-family)
    where z = preserves (Tr.lift σ) Before.Next After.Next next-fit callback (G.reply (N.term destination)) q

  licensed : Before.Receipt → After.Receipt
  licensed r = After.checked (key-ok checked-key) (permit-ok checked-permit)
    (destination-ok checked-destination) (callback-ok checked-callback)
    where open Before.Receipt r

-- On the unindexed request interface both roots may have different
-- spines. The destination rebuilds all layouts and all four request proofs.
module Parked {Γ Δ} (T : G.Tel Γ) (U : G.Tel Δ) (v : G.Valid T) (w : G.Valid U)
  (m : Map.Args Δ Γ) (paid : Map.Paid T U m) (input : Wire.Packet) (o : Wire.At.Opening T v input) where
  module Input = Wire.At.Opening T v input o
  module R = Recheck T U v w (M.slots m) (M.paid-fit T U m paid) Input.operands

  operands = move (M.slots m) Input.operands
  packet = Wire.emit operands
  module Output = Wire.At U w packet

  admitted : Output.Opening
  admitted = Output.opened operands refl (R.licensed Input.receipt)

  reopens : Output.status Output.decide ≡ Output.licensed Gate.ready
  reopens = Output.ready Output.decide admitted
