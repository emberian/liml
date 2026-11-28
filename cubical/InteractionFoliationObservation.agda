{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; fiber; equiv-proof)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Int using (ℤ; 0≢1-ℤ)
import Cubical.Homotopy.Connected as Connected
import Cubical.HITs.PropositionalTruncation as Tr
import Cubical.HITs.S1 as Circle
import InteractionFoliationClock as Clock
import InteractionFoliationRecovery as Recovery
import InteractionMachine as I
import ResidentProtocol as RP

-- At a declared observation level, clients may recover all policies at
-- a lossy report. For h-level n the exact requirement is contractibility
-- of the n-truncation of every origin fiber (the library's numbering).
module AtLevel {ℓ} {H B : Type ℓ} (q : H → B) (n : ℕ) where
  module U = Recovery.Universal q
  All = (P : B → TypeOfHLevel ℓ n) (saved : ∀ x → fst (P (q x))) →
    fiber (U.pre (λ b → fst (P b))) saved

  decode : Connected.isConnectedFun n q → All
  decode c P saved = equiv-proof (Connected.elim.isEquivPrecompose q n P c) saved .fst

  required : All → Connected.isConnectedFun n q
  required all = Connected.elim.isConnectedPrecompose q n λ P →
    (λ saved → fst (all P saved)) , (λ saved → snd (all P saved))

  exact : All ≃ Connected.isConnectedFun n q
  exact = isoToEquiv (iso required decode
    (λ _ → isPropΠ (λ _ → isPropIsContr) _ _)
    (λ all → funExt λ P → funExt λ saved →
      equiv-proof (Connected.elim.isEquivPrecompose q n P (required all)) saved .snd (all P saved)))

-- A clock collects a phase adjustment and a confirmation into one atomic
-- turn. Closing the dialog discards its adjustment from the visible report.
module Dialog (Choice : Type) where
  data Stage : Type where
    dial accept : Stage

  S : RP.Signature ℓ-zero ℓ-zero ℓ-zero
  RP.Signature.World S = Stage
  RP.Signature.Command S _ = Unit
  RP.Signature.Answer S dial _ = Choice
  RP.Signature.Answer S accept _ = Unit
  RP.Signature.next S dial _ _ = accept
  RP.Signature.next S accept _ _ = dial

  ui : (w : Stage) → I.Live S w
  I.offer (ui w) = tt
  I.react (ui dial) adjust = ui accept
  I.react (ui accept) confirm = ui dial

  module M = Clock.At S
  module W = M.With (λ _ → Unit)
  module A = W.By (λ _ _ _ → W.P.call tt (λ _ → W.P.ret tt))

  initial : A.Position
  initial = (dial , ui dial) , tt

  Receipt = A.B.Block initial
  record-turn : Choice → Receipt
  record-turn c = c , tt , tt*

  -- The receipt contains exactly the choice, plus contractible evidence
  -- of having supplied the compulsory confirmation and reached return.
  archive : Choice ≃ Receipt
  archive = isoToEquiv (iso record-turn fst (λ _ → refl) (λ _ → refl))

  close : Receipt → Unit
  close _ = tt

  module U = Recovery.Universal close

  erased : ∀ {p} (P : Unit → Type p) → isProp (P tt) → (a : Choice) →
    (saved : (r : Receipt) → P (close r)) → fiber (U.pre P) saved
  erased P prop a saved = (λ _ → saved (record-turn a)) ,
    funExt λ r → prop (saved (record-turn a)) (saved r)

-- Both alternatives of an ordinary switch are genuine receipts. Every
-- proposition-valued policy survives, while an editor that reads its bit
-- already refutes set-valued uniform recovery.
module Switch where
  module D = Dialog Bool
  module Props = AtLevel D.close 1

  propositions : Props.All
  propositions P = D.erased (λ b → fst (P b)) (snd (P tt)) false

  lost-bit : fiber (D.U.pre (λ _ → Bool)) fst → ⊥
  lost-bit (read , law) = false≢true
    (sym (funExt⁻ law (D.record-turn false)) ∙ funExt⁻ law (D.record-turn true))

-- A continuous dial loses strictly higher information. Every set-valued
-- reader can close the dialog using one base reading. A proof that relates
-- all dial positions merely suffices because each comparison then is a
-- proposition. A clock-valued editor can still detect a winding.
module Dial where
  module D = Dialog Circle.S¹
  module Sets = AtLevel D.close 2

  sets : Sets.All
  sets P saved = (λ _ → saved (D.record-turn Circle.base)) ,
    funExt λ r → Tr.rec (snd (P tt) _ _)
      (λ p → cong (λ c → saved (D.record-turn c)) p) (Circle.isConnectedS¹ (fst r))

  lost-clock : fiber (D.U.pre (λ _ → Circle.S¹)) fst → ⊥
  lost-clock (read , law) = 0≢1-ℤ (cong Circle.winding (isSetFromContr _ _ refl Circle.loop))
    where
    contraction : isContr Circle.S¹
    contraction = read tt , λ c → funExt⁻ law (D.record-turn c)
    isSetFromContr : isSet Circle.S¹
    isSetFromContr = isProp→isSet (isContr→isProp contraction)

  no-groupoid-decoder : AtLevel.All D.close 3 → ⊥
  no-groupoid-decoder all = lost-clock (all (λ _ → Circle.S¹ , Circle.isGroupoidS¹) fst)

  -- A reader supplied with an explicit loop has a different input type
  -- from a reader supplied only with a point of the dial. Integer winding
  -- is set-valued on the former. It distinguishes two archive paths whose
  -- projections to the closed dialog are definitionally the same path.
  anchor : D.Receipt
  anchor = D.record-turn Circle.base

  once : anchor ≡ anchor
  once = cong D.record-turn Circle.loop

  read-winding : (anchor ≡ anchor) → ℤ
  read-winding p = Circle.winding (cong fst p)

  forget-loop : (anchor ≡ anchor) → tt ≡ tt
  forget-loop = cong D.close

  loop-unreadable : fiber (λ (m : (tt ≡ tt) → ℤ) p → m (forget-loop p)) read-winding → ⊥
  loop-unreadable (m , agrees) = 0≢1-ℤ (sym (funExt⁻ agrees refl) ∙ funExt⁻ agrees once)
