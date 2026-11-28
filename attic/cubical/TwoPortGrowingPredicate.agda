{-# OPTIONS --cubical --safe --guardedness #-}
module TwoPortGrowingPredicate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; secEq)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt; tt*)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import FiberGrowth
import TwoPortTicketDescent as Policy

-- Open a guard holding the old evidence equivalences. The independent
-- respondent supplies a complete repair for the growth. The suspended
-- program installs an interpretation valid in every two-port chart.
module Install {o n b e m} {Old : Type o} {New : Type n} {Seam : Type b}
  (l : Seam → Old) (r : Seam → New) (E : Pushout l r → Type e)
  (Meaning : Type m) (license : Meaning ≃ ((x : Pushout l r) → E x))
  (saved : FiberGrowth.Growth.Saved l r E) where
  module G = FiberGrowth.Growth l r E
  module A = G.Await saved
  module VM = A.VM

  Installed = fiber (λ meaning → G.restrict (fst license meaning)) saved
  Repair = G.Residual saved

  private
    grant : (d : Repair) → Installed
    grant d = invEq license (G.extend saved d)
      , cong G.restrict (secEq license (G.extend saved d))

  Result : A.Cut → Type (ℓ-max m (ℓ-max o e))
  Result A.pending = Lift {j = ℓ-max m (ℓ-max o e)} ⊥
  Result (A.accepted _) = Installed

  resident : VM.Program Result A.pending
  resident = VM.call tt λ d → VM.ret (grant d)

  reply : Repair → VM.Play resident
  reply d = d , tt*

  interpretation : (d : Repair) → Meaning
  interpretation d = fst (VM.value resident (reply d))

  reading : (d : Repair) (x : Pushout l r) → E x
  reading d = fst license (interpretation d)

  restored : (d : Repair) → reading d ≡ G.extend saved d
  restored d = secEq license (G.extend saved d)

  old : (d : Repair) (x : Old) → reading d (inl x) ≡ saved x
  old d x j = restored d j (inl x)

  fresh : (d : Repair) (y : New) → reading d (inr y) ≡ fst d y
  fresh d y j = restored d j (inr y)

  -- This square records which path identifies the old and incoming
  -- policies. The witness can matter even when both endpoints coincide.
  seam : (d : Repair) (z : Seam) →
    PathP (λ j → PathP (λ i → E (push z i))
                         (old d (l z) j) (fresh d (r z) j))
      (λ i → reading d (push z i)) (snd d z)
  seam d z j i = restored d j (push z i)

module Guard {o n b e} {Old : Type o} {New : Type n} {Seam : Type b}
  (l : Seam → Old) (r : Seam → New) (P : Pushout l r → Bool → Type e)
  (saved : Policy.Grow.G.Saved l r P) where
  module Cut = Policy.Grow l r P
  open Install l r (λ x → P x false ≃ P x true) Cut.Pred.Extension Cut.Pred.survives saved public

module ConflictingSeam (saved : Policy.TwistedArrival.Gate.G.Saved) where
  module Obstruction = Policy.TwistedArrival
  module Open = Guard Obstruction.T.pt Obstruction.T.pt Obstruction.P saved

  no-completed-play : Open.VM.Play Open.resident → ⊥
  no-completed-play story = Obstruction.cannot-repair saved (fst story)
