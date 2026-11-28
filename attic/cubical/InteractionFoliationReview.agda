{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationReview where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; equiv-proof; _≃_; idIsEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Relation.Nullary using (¬_)
import InteractionMachine as I
import ResidentProtocol as RP
import InteractionFoliationClock as Clock
import InteractionFoliationRecovery as Recovery
import InteractionFoliation as Editing

-- The draft is editable between selection and confirmation. One branch
-- grants a two-way confirmation, whereas the other only admits acknowledge.
data Stage : Type where
  lobby : Stage
  review : Bool → Stage

Confirm : Bool → Type
Confirm false = Unit
Confirm true = Bool

S : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World S = Stage
RP.Signature.Command S lobby = Unit
RP.Signature.Command S (review draft) = Bool
RP.Signature.Answer S lobby _ = Bool
RP.Signature.Answer S (review draft) displayed = Confirm displayed
RP.Signature.next S lobby _ draft = review draft
RP.Signature.next S (review _) _ _ = lobby

ui : (s : Stage) → I.Live S s
I.offer (ui lobby) = tt
I.offer (ui (review draft)) = draft
I.react (ui lobby) draft = ui (review draft)
I.react (ui (review draft)) _ = ui lobby

module M = Clock.At S
module W = M.With (λ _ → Unit)
module P = W.P

-- The clock method itself asks for the next legal UI reply before returning.
two : (x : M.Shot) → Unit → (a : M.Event x) → P.Program (λ _ → Unit) (M.step x a)
two x _ a = P.call tt (λ _ → P.ret tt)
module A = W.By two

start : M.Shot
start = lobby , ui lobby

z : A.Position
z = start , tt

Receipt = A.B.Block z

one : (b : Bool) → M.Prefix start
one b = M.Cut.event b M.Cut.here

-- After either confirmation every component of the endpoint agrees:
-- the cut, the running UI, and the following grouped resident.
settles : (r : Receipt) → A.B.move z r ≡ z
settles (b , c , _) = refl

all-boundaries : (h : A.Blocks z) → fst (fst (A.Outer.cut h)) ≡ lobby
all-boundaries A.Outer.here = refl
all-boundaries (A.Outer.event (b , c , _) h) = all-boundaries h

phase : Stage → Bool
phase lobby = false
phase (review _) = true

-- No number of atomic frames exposes the draft as a live edit point.
-- Even its cut cannot agree with a grouped boundary.
cannot-stop : ∀ b (h : A.Blocks z) → ¬ (M.Cut.cut (A.upstream h) ≡ M.Cut.cut (one b))
cannot-stop b h p = false≢true (cong phase
  (sym (all-boundaries h) ∙ sym (cong fst (A.boundary h)) ∙ p))

-- An archive carrying the selected branch reconstructs the draft after
-- the fact. Replaying the two preserved answers separately is possible.
draft-cut : Bool → M.Shot
draft-cut b = M.reopen (one b)

middle : Receipt → M.Shot
middle r = draft-cut (r .fst)

module BySelection = Recovery.Along (λ (r : Receipt) → r .fst)
  (λ _ → M.Shot) (λ _ → M.Shot) (λ _ s → s)
restore-draft : fiber BySelection.restrict middle
restore-draft = draft-cut , refl

-- Sending only the settled endpoint identifies opposite drafts. Their
-- actual intermediate *residents* still offer different editable values.
finish : Receipt → M.Shot
finish r = fst (A.B.move z r)

module ByEndpoint = Recovery.Along finish (λ _ → M.Shot) (λ _ → M.Shot) (λ _ s → s)

shown : M.Shot → Bool
shown (lobby , m) = false
shown (review _ , m) = I.offer m

left right : Receipt
left = false , tt , tt*
right = true , false , tt*

endpoint-cannot-restore : ¬ fiber ByEndpoint.restrict middle
endpoint-cannot-restore (policy , agrees) =
  false≢true (cong shown (sym (funExt⁻ agrees left) ∙ funExt⁻ agrees right))

-- Retaining the branch was sufficient for this editor, even though its
-- report forgets the user's second decision. The dependent origin probe
-- rules out uniform recovery of arbitrary archived policies.
selected : Receipt → Bool
selected = fst

module U = Recovery.Universal selected

action : (displayed : Bool) → Confirm displayed → Bool
action false _ = false
action true consent = consent

confirmation : Receipt → Bool
confirmation (b , c , _) = action b c

other : Receipt
other = true , true , tt*

forget-confirmation : ¬ U.Probe
forget-confirmation x = false≢true (cong (λ y → confirmation (fst y))
  (sym (c .snd (right , refl)) ∙ c .snd (other , refl)))
  where c = equiv-proof (U.reflect x) true

no-universal-policy : ¬ U.All
no-universal-policy k = forget-confirmation (k U.Origin U.checkpoint)

-- For any proposed report format, being able to recover the prior editable
-- screenshot is equivalent to being able to read the selected draft bit.
-- The two conversions reuse the actual producer, so neither demands the
-- eventual confirmation. A decoder may choose arbitrary defaults at reports
-- this interaction never emits; no equality of those defaults is claimed.
module Minimum {r} {Report : Type r} (send : Receipt → Report) where
  module Bits = Recovery.Along send (λ _ → Bool) (λ _ → Bool) (λ _ b → b)
  module Shots = Recovery.Along send (λ _ → M.Shot) (λ _ → M.Shot) (λ _ s → s)

  read-selection : fiber Shots.restrict middle → fiber Bits.restrict selected
  read-selection (archive , reopen) =
    (λ z → shown (archive z)) , (λ i r → shown (reopen i r))

  reopen-draft : fiber Bits.restrict selected → fiber Shots.restrict middle
  reopen-draft (read , keeps) =
    (λ z → draft-cut (read z)) , (λ i r → draft-cut (keeps i r))

-- Change the editor at its reconstructed cut. The chosen UI presentation
-- changes the *type* of the next input even though the cut remains review b.
amend : (b displayed : Bool) → I.Live S (review b)
I.offer (amend b displayed) = displayed
I.react (amend b displayed) _ = ui lobby

-- Reusing an old outcome asks for an actual reply to the amended resident
-- together with an identification of its effect. Comparing terminal cuts
-- cannot supply the missing confirmation.
Replay : (r : Receipt) (displayed : Bool) → Type
Replay (b , old , _) displayed = fiber (action displayed) (action b old)

regraft : ∀ (r : Receipt) displayed → Replay r displayed → M.Shot
regraft (b , old , _) displayed (a , keeps) =
  M.step (review b , amend b displayed) a

reopens-lobby : ∀ r displayed (proof : Replay r displayed) →
  regraft r displayed proof ≡ start
reopens-lobby (b , old , _) displayed proof = refl

replay-all-on-growth : ∀ r → isContr (Replay r true)
replay-all-on-growth (b , old , _) = equiv-proof (idIsEquiv Bool) (action b old)

replay-on-contraction : ∀ r → Replay r false ≃ (false ≡ confirmation r)
replay-on-contraction (b , old , _) =
  isoToEquiv (iso snd (tt ,_) (λ _ → refl) (λ _ → refl))

old-denial-replays : Replay right false
old-denial-replays = tt , refl

old-consent-rejected : ¬ Replay other false
old-consent-rejected p = false≢true (snd p)

-- Every old boundary is in the lobby. Admitting fine-grained editing
-- creates a genuine counterexample to that saved universal assertion.
module Edit = Editing.Edits.With.By.At S (λ _ → Unit) two z

draft-is-new : (b : Bool) → Edit.Interior
draft-is-new b = one b , λ { (k , fits) → cannot-stop b k (cong M.Cut.cut fits) }

module Settled = Edit.Policy (λ h → M.Cut.cut h ≡ lobby)

old-settled : Settled.Old
old-settled k = cong fst (A.boundary k) ∙ all-boundaries k

cannot-export-settled : ¬ fiber Settled.restrict old-settled
cannot-export-settled preserved = true≢false
  (cong phase (fst (Settled.extensions old-settled) preserved (draft-is-new true)))
