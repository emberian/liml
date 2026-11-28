{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeSliceImage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _≟_)
open import Cubical.Data.List.Base using (List; []; _∷_; rev)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as C
import GenerativeFreshAdmission as Fresh
import GenerativeSupportMask as M
import GenerativeRequestSlice as Slice
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as St
import GenerativeNativeCut as Cut
import GenerativeNativeImage as N
import GenerativeWireImage as W

ground : ∀ {Γ} (m : M.Mask Γ) → Q.Ground Γ → Q.Ground (M.select m)
ground M.nil Q.emptyG = Q.emptyG
ground (M.mark m false) (Q.keyG g) = ground m g
ground (M.mark m true) (Q.keyG g) = Q.keyG (ground m g)
ground (M.mark m false) (Q.ticketG g) = ground m g
ground (M.mark m true) (Q.ticketG g) = Q.ticketG (ground m g)

-- Project an admitted original program after paying for the full cut.
-- The small native plan keeps all clock steps and serializes just the
-- declaration rows in the dependency closure of the four source trees.
module Image {Γ} (s : C.ScopeCode Γ) (d : A.Operands Γ) (well : C.Well s)
  (r : A.At.Receipt (C.scope s) (C.valid s well) d) (g : Q.Ground Γ) (ρ : St.D.Env Γ) where
  module Job = Slice.Compile s d
  module At = Job.At well
  ren = M.include Job.mask
  kept = ground Job.mask g
  projected = St.D.renEnv ren ρ
  private
    module Transfer = Fresh.Frame (C.scope Job.scope) (C.scope s) At.keep At.whole ren
      (M.injective Job.mask) (Slice.Scope.reindexes Job.shortened) Job.operands
    small = Transfer.behind (subst (A.At.Receipt (C.scope s) At.whole) (sym Job.complete-source) r)
  original = At.Whole.Receipt.request r
  request = At.Local.Receipt.request small
  store = St.store (O.lower-layout g (C.scope s)) ρ
  visible = St.store (O.lower-layout kept (C.scope Job.scope)) projected

  packet : (E : Cut.Fact → Type) (home : Bool) → Cut.Cut.Paid E home store → List Bool → List ℕ
  packet E home _ = N.packet kept At.keep request projected home

module Table (facts : List Cut.Fact) (home : Bool) where
  module At = Cut.Cut (Cut.In facts) home

  pay : (rows : List St.Slot) → Dec (At.Paid rows)
  pay [] = yes tt*
  pay (St.name _ _ ∷ xs) with pay xs
  ... | no missing = no (λ p → missing (fst p))
  ... | yes paid = yes (paid , tt*)
  pay (St.ticket _ k t ∷ xs) with pay xs | (Cut.has facts (At.src , k , t) ≟ true)
  ... | no missing | _ = no (λ p → missing (fst p))
  ... | yes _ | no missing = no (λ p → missing (snd p))
  ... | yes paid | yes grant = yes (paid , grant)

  audited : ∀ {Γ} (s : C.ScopeCode Γ) (d : A.Operands Γ) (w : C.Well s)
    (r : A.At.Receipt (C.scope s) (C.valid s w) d) (g : Q.Ground Γ) (ρ : St.D.Env Γ) → List Bool → List ℕ
  audited s d w r g ρ route = send (pay I.store)
    where
    module I = Image s d w r g ρ
    send : Dec (At.Paid I.store) → List ℕ
    send (no _) = []
    send (yes paid) = I.packet (Cut.In facts) home paid route

  opened : (im : W.Image) (g : Q.Ground (W.Image.spine im)) (o : W.Origin im)
    (ρ : St.D.Env (W.Image.spine im)) → List Bool → List ℕ
  opened im g o = audited Src.scope Src.operands Src.formed
    (W.Fields.seal (C.scope Src.scope) Src.operands Src.valid Src.checked) g
    where
    module Src = W.Origin o

  open-words : (im : W.Image) → Q.Ground (W.Image.spine im) → List ℕ → List Bool → List ℕ
  open-words im g vals route with W.open-image im | N.read-world g (rev vals)
  ... | yes o | just (N.world ρ) = opened im g o ρ route
  ... | _ | _ = []
