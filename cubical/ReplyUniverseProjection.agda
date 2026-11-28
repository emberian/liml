{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; equivFun)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (Bool; true; false; true≢false; false≢true; isSetBool; not; _and_; _or_; _≟_)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import Agda.Builtin.Nat using (_==_)
open import ReplyUniverse
open import ReplyUniverseTyping
import ReplyUniverseCodec as Wire
import ReplyUniverseProtocol as R
import ReplyUniverseCut as Cut
import TwoPort as Port
import ReplyUniverseGrowth as Growth

-- fh_receiver and fh_address of cake/fieldHandoffExampleScript.sml.
at : ℕ → Ty
at n = RGround (var (suc n)) (add (var n) (var (n + 4)))

receiver = read RNat (read (at 0) (yield (at 1) (var 0)))

words : Words
words = 3 ∷ 11 ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 0 ∷ 5 ∷ 2 ∷ 7 ∷ 0 ∷ 0 ∷
        9 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 4 ∷ 2 ∷ 7 ∷ 2 ∷ 1 ∷ 6 ∷ []

source : Wire.encode receiver [] ≡ words
source = refl

parsed : Wire.parse words ≡ just (receiver , [])
parsed = refl

-- The exact source callback telescope, specialized to key x + 1 on
-- one local. A witness here belongs to the actual or warrant namespace.
key = add (var 0) (lit 1)
Γ = RNat ∷ RGround (add (lit 2) (var 2)) (rename (λ i → 3 + i) key) ∷
  RGround (var 1) (rename (λ i → 2 + i) key) ∷ RNat ∷ RNat ∷ RNat ∷ []

reading-type : WF (RNat ∷ Γ) (at 0)
reading-type = indexed (fetch (there here))
  (plus (fetch here) (fetch (there (there (there (there here))))))

witness-type : WF (at 0 ∷ RNat ∷ Γ) (at 1)
witness-type = indexed (fetch (there (there here)))
  (plus (fetch (there here)) (fetch (there (there (there (there (there here)))))))

formation : Formed Γ receiver
formation = readT number (readT reading-type (returnT witness-type (fetch here)))

member : ℕ → ℕ → ℕ → List Fact → Bool
member r k n [] = false
member r k n (fact s l m ∷ xs) = ((r == s) and (k == l) and (n == m)) or member r k n xs

Allowed : List Fact → ℕ → ℕ → ℕ → Type
Allowed fs r k n = member r k n fs ≡ true

source-facts = fact 0 13 100 ∷ fact 1 13 101 ∷ fact 2 13 200 ∷ fact 3 13 201 ∷
               fact 2 13 202 ∷ fact 3 13 203 ∷ []

module Flight (swap : Bool) where
  bit : ℕ
  bit = Cubical.Data.Bool.if swap then 1 else 0

  -- These callback rows and receipts occur in rup_packet. The value
  -- acknowledged by the remote vat is pulled back before this program runs.
  row = (12 + bit) ∷ 202 ∷ 100 ∷ (2 + bit) ∷ 0 ∷ 12 ∷ []
  receipt = 1 ∷ 13 ∷ 0 ∷ bit ∷ (2 + bit) ∷ 100 ∷ (100 + bit) ∷ 202 ∷ (202 + bit) ∷ (12 + bit) ∷ []
  target = ground (12 + bit) (49 + bit)
  witness = 87 + bit
  fs = fact (12 + bit) (49 + bit) witness ∷ source-facts
  module M = R.Model (Allowed fs)

  reached : walk receiver row (47 ∷ []) ≡ just (read (at 0) (yield (at 1) (var 0)) , 47 ∷ row)
  reached = refl

  next-addr : address (at 0) (47 ∷ row) ≡ target
  next-addr = refl

  full : R.finish receiver row (47 ∷ witness ∷ []) ≡ just (target , witness)
  full = refl

  output = 9 ∷ (receipt ++ address-words target ++ witness ∷ [])

module Idle = Flight false
module Swap = Flight true

idle-rows : Idle.M.C.Env Γ (registers Idle.row)
idle-rows = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*

swap-rows : Swap.M.C.Env Γ (registers Swap.row)
swap-rows = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*

idle-play : Idle.M.P.Play (Idle.M.run formation Idle.row idle-rows)
idle-play = tt* , (47 , tt*) , (tt* , tt* , tt*) , (87 , refl) , (tt* , tt* , tt*) , tt* , tt*

swap-play : Swap.M.P.Play (Swap.M.run formation Swap.row swap-rows)
swap-play = tt* , (47 , tt*) , (tt* , tt* , tt*) , (88 , refl) , (tt* , tt* , tt*) , tt* , tt*

idle-readback : Idle.M.erase (Idle.M.P.value (Idle.M.run formation Idle.row idle-rows) idle-play) ≡ (ground 12 49 , 87)
idle-readback = refl
swap-readback : Swap.M.erase (Swap.M.P.value (Swap.M.run formation Swap.row swap-rows) swap-play) ≡ (ground 13 50 , 88)
swap-readback = refl

-- The other flight’s fact fails each way. Both are structurally well
-- typed, and the shared source words carry neither fact.
idle-denies-swap : Idle.M.C.Evidence Swap.target Swap.witness → ⊥
idle-denies-swap = false≢true
swap-denies-idle : Swap.M.C.Evidence Idle.target Idle.witness → ⊥
swap-denies-idle = false≢true

idle-native : Idle.output ≡ 9 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 2 ∷ 100 ∷ 100 ∷ 202 ∷ 202 ∷ 12 ∷ 1 ∷ 12 ∷ 49 ∷ 87 ∷ []
idle-native = refl
swap-native : Swap.output ≡ 9 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 3 ∷ 100 ∷ 101 ∷ 202 ∷ 203 ∷ 13 ∷ 1 ∷ 13 ∷ 50 ∷ 88 ∷ []
swap-native = refl

-- A field can select a branch whose *return type* differs. This variant
-- reads the clock directly on zero. Other readings request the dependent witness.
choice = read RNat (branch (var 0) (lit 0) (yield RNat (var 4)) (read (at 0) (yield (at 1) (var 0))))
choice-formation : Formed Γ choice
choice-formation = readT number (splitT (fetch here) literal
  (returnT number (fetch (there (there (there (there here))))))
  (readT reading-type (returnT witness-type (fetch here))))
clock-arm : R.finish choice Swap.row (0 ∷ []) ≡ just (nat , 3)
clock-arm = refl
ground-arm : R.finish choice Swap.row (47 ∷ 88 ∷ []) ≡ just (ground 13 50 , 88)
ground-arm = refl

module Inspect (fs : List Fact) where
  module C = Cut.At (Allowed fs)
  module D = C.Decide (λ r k v → member r k v fs ≟ true)
  observe : (vs : Words) → (E : C.M.C.Env Γ (registers vs)) → Words → Maybe (Addr × ℕ)
  observe vs E xs = map-Maybe (λ ρ → C.M.erase (C.M.P.value (C.M.run formation vs E) ρ))
                              (D.receive formation vs E xs)

module I = Inspect Idle.fs
module S = Inspect Swap.fs

admitted-idle : I.observe Idle.row idle-rows (47 ∷ 87 ∷ []) ≡ just (ground 12 49 , 87)
admitted-idle = refl
admitted-swap : S.observe Swap.row swap-rows (47 ∷ 88 ∷ []) ≡ just (ground 13 50 , 88)
admitted-swap = refl

-- A recipient can still validate the callback registers after this grant
-- changes. It redemands the exact new field at the resume point.
idle-row-under-swap-cut : Swap.M.C.Env Γ (registers Idle.row)
idle-row-under-swap-cut = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*
swap-row-under-idle-cut : Idle.M.C.Env Γ (registers Swap.row)
swap-row-under-idle-cut = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*

revoked-idle : S.observe Idle.row idle-row-under-swap-cut (47 ∷ 87 ∷ []) ≡ nothing
revoked-idle = refl
revoked-swap : I.observe Swap.row swap-row-under-idle-cut (47 ∷ 88 ∷ []) ≡ nothing
revoked-swap = refl

-- Read a charted port only at the standard endpoint. TwoPort.swap is
-- an actual universe loop based there. Its action changes the chosen
-- numeric projection even though its starting and ending world coincide.
observe-clock : (Port.standard ≡ Port.standard) → Bool → Words
observe-clock p start = Flight.output (subst Port.Address p start)

clock-action : ∀ start → observe-clock Port.swap start ≡ Flight.output (not start)
clock-action start = cong Flight.output (Port.rename start)

closed-idle : observe-clock refl false ≡ Idle.output
closed-idle = cong Flight.output (substRefl {B = Port.Address} {x = Port.standard} false)
closed-swap : observe-clock Port.swap false ≡ Swap.output
closed-swap = clock-action false

module NewGrant where
  include-grant : ∀ r k n → Allowed source-facts r k n → Allowed Swap.fs r k n
  include-grant r k n h with (r == 13) and (k == 50) and (n == 88)
  ... | true = refl
  ... | false = h

  module A = Growth.Along include-grant
  before : A.Old.F.C.Env Γ (registers Swap.row)
  before = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*

  one : ∀ g h → isProp (fiber (A.fact-map g) h)
  one (fact r k v) h = isPropΣ (isSetBool _ _) (λ _ → isProp→isSet (isSetBool _ _) _ _)
  find : ∀ g h → Dec (fiber (A.fact-map g) h)
  find (fact r k v) h with member r k v source-facts ≟ true
  ... | yes old = yes (old , isSetBool _ _ _ h)
  ... | no denied = no λ o → denied (fst o)

  module Q = Growth.Sections.For include-grant one find choice-formation Swap.row before swap-rows
  module E = A.Executions choice-formation Swap.row before swap-rows

  kept-play : Q.Old
  kept-play = tt* , (0 , tt*) , tt* , tt* , tt* , tt* , tt*

  kept-clock : R.finish choice Swap.row (A.New.F.M.fields E.new-run (E.promote kept-play)) ≡ just (nat , 3)
  kept-clock = cong (R.finish choice Swap.row) (E.keep-words kept-play)

  new-play : Q.New
  new-play = tt* , (47 , tt*) , tt* , tt* , (tt* , tt* , tt*) , (88 , refl) , (tt* , tt* , tt*) , tt* , tt*

  -- The erased answer is ordinary data, yet this particular run was
  -- impossible before the new address was admitted.
  singleton-demand : Growth.manifest choice Swap.row (47 ∷ 88 ∷ []) ≡ just (fact 13 50 88 ∷ [])
  singleton-demand = refl

  fresh : fiber E.promote new-play → ⊥
  fresh old = false≢true (fst (fst (equivFun (E.exact-origins new-play) old)))

  additional : Q.Fresh
  additional = new-play , fresh

  -- "This execution has a historical origin" holds everywhere in the
  -- old system. A section extending it would supply an origin for new-play.
  History : Q.New → Type
  History = fiber E.promote
  inherited : (α : Q.Old) → History (Q.promote α)
  inherited α = α , refl
  blocked-extension : fiber (Q.Predicate.restrict History) inherited → ⊥
  blocked-extension section = fresh (fst section new-play)

unchosen-demand : Growth.manifest choice Swap.row (0 ∷ []) ≡ just []
unchosen-demand = refl
