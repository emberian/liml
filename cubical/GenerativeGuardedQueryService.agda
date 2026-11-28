{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedQueryService where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; rev; _++_; length)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (no; yes)
import GenerativeNativeCut as Cut
import GenerativeNativeImage as Native
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeWire as Wire
import GenerativeWireScope as Decl
import GenerativeAnnotatedScope as C
import GenerativeGuardedGroundQuery as Source
import GenerativeGuardedCertificate as Cert
import GenerativeGuardedCertificateWords as Words
import GenerativeGuardedPatch as Patch
import GenerativeGuardedPatchCheck as Payment

data Command : Type where
  prove : Command
  reopen : List ℕ → Command
  repair : (original replacement : List ℕ) → Command

module At (facts : List Cut.Fact) (home : Bool) (rows : List Source.Row) where
  module Gate = Source.Current facts home rows
  module Proof = Cert.At ℕ ℕ Gate.VM.M.Paid Gate.allowed

  module Pay = Payment.At ℕ ℕ Gate.VM.M.Paid Gate.allowed
  Closed = Source.S.Family Gate.VM.M.Paid []

  repaired : (f : Closed) → Patch.Lens → Cert.Code → List ℕ
  repaired f z piece with Pay.verify f Gate.Bill.src tt* z piece
  ... | Cert.blocked invalid = 11 ∷ Words.issue invalid
  ... | Cert.ok grant with Proof.reopen f Gate.Bill.src tt* (Patch.fill z piece)
  ...   | Cert.ok _ = 9 ∷ Words.send (Patch.fill z piece)
  ...   | Cert.blocked remaining = 10 ∷ length updated ∷ (updated ++ Words.issue remaining)
    where updated = Words.send (Patch.fill z piece)

  install : (f : Closed) → Cert.Code → Cert.Code → List ℕ
  install f original piece with Proof.reopen f Gate.Bill.src tt* original
  ... | Cert.ok _ = 8 ∷ []
  ... | Cert.blocked debt with Patch.find original debt
  ...   | nothing = 6 ∷ Words.issue debt
  ...   | just (z , _ , _) = repaired f z piece

  pay : (f : Closed) → List ℕ → List ℕ → List ℕ
  pay f original piece with Words.parse original | Words.parse piece
  ... | nothing | _ = 7 ∷ []
  ... | just _ | nothing = 12 ∷ []
  ... | just archive | just witness = install f archive witness

  -- Replay receives the source, table and certificate independently.
  -- A new universal branch is visited even if another branch already
  -- authorizes the same written paid operand.
  qualified : ∀ {Γ} (g : Q.Ground Γ) (s : C.ScopeCode Γ) (v : C.Well s) (ρ : Store.D.Env Γ) →
    (f : Source.Query) → Command → List ℕ
  qualified g s v ρ f cmd = finish (Stage.check f) cmd
    where
    module Stage = Gate.At g s v ρ
    finish : Stage.Result f → Command → List ℕ
    finish (Stage.malformed-subject _) _ = 2 ∷ []
    finish (Stage.unpaid _) _ = 3 ∷ []
    finish (Stage.decided _ _ (no _)) prove = 4 ∷ []
    finish (Stage.decided t p (yes w)) prove = 5 ∷ Words.send (Proof.emit family Gate.Bill.src tt* w)
      where
      module Admitted = Stage.Closed f t p
      family = Source.S.map-family (Gate.VM.read-at ρ Admitted.η) Admitted.issued
    finish (Stage.decided t p _) (repair original piece) =
      pay (Source.S.map-family (Gate.VM.read-at ρ Admitted.η) Admitted.issued) original piece
      where module Admitted = Stage.Closed f t p
    finish (Stage.decided t p d) (reopen ws) with Words.parse ws
    ... | nothing = 7 ∷ []
    ... | just supplied with Proof.reopen family Gate.Bill.src tt* supplied
      where
      module Admitted = Stage.Closed f t p
      family = Source.S.map-family (Gate.VM.read-at ρ Admitted.η) Admitted.issued
    ...   | Cert.ok _ = 8 ∷ []
    ...   | Cert.blocked debt = 6 ∷ Words.issue debt

  run : ∀ {Γ} → Q.Ground Γ → List Wire.RawForm → List ℕ → Source.Query → Command → List ℕ
  run {Γ} g decls vals f cmd with Decl.scopeAt Γ decls
  ... | no _ = 0 ∷ []
  ... | yes (s , _ , well) with Native.read-world g (rev vals)
  ...   | nothing = 1 ∷ []
  ...   | just (Native.world ρ) = qualified g s well ρ f cmd
