{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Bool using (Bool; false; true; not; notnot; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; negsuc; -_; -Involutive; _+_; _-_; +Comm; +Assoc; minusPlus)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.S1.Base as Circle
import ConversionFrame
import ConversionSyntaxClockFrame as Channel
open import ReflectedParametricGrowth using (module Clock)
import ForkMergeClock as Resident
import ReflectedWinding
import TicketCompilation as Native
import TwoPort as Port
import OpenImageSyntax as Wire

module W = ReflectedWinding.Closed
open W using (origin; replay; carry; turns; carry-replay; carry-adds-turns)
module P = Resident.P

-- At the marked clock, a vat can keep the same permit while its reply
-- address moves. Resident.Ticket is the reply family of the reflected key.
Packet : Resident.Key → Type
Packet k = Unit × Resident.Ticket k

module Frames = ConversionFrame.Paths Packet

Loop = origin ≡ origin
atCut : ℤ → Frames.Point
atCut z = origin , tt , z

cross : (p : Loop) (z : ℤ) → Frames.Trip (atCut z) (atCut (carry p z))
cross p z = p , λ i → tt , subst-filler Resident.Ticket p z i

-- Every possible lift, including one supplied by another vat, delivers
-- the transported evidence. The equality of base keys alone allows all
-- of these windings.
read-trip : {a b : ℤ} (t : Frames.Trip (atCut a) (atCut b)) →
            carry (fst t) a ≡ b
read-trip t = fromPathP {A = λ i → Resident.Ticket (fst t i)} (λ i → snd (snd t i))

resume : (prefix suffix : Loop) (z : ℤ) →
  Frames.Trip (atCut z) (atCut (carry suffix (carry prefix z)))
resume prefix suffix z = Frames.join (cross prefix z) (cross suffix (carry prefix z))

private
  reach : (a target : ℤ) → a + (target - a) ≡ target
  reach a target = +Comm a (target - a) ∙ minusPlus a target

  slide : (a b s : ℤ) → (a + s) + (b - a) ≡ b + s
  slide a b s = sym (+Assoc a s (b - a)) ∙ cong (a +_) (+Comm s (b - a))
              ∙ +Assoc a (b - a) s ∙ cong (_+ s) (reach a b)

module Observation {v : Level} {V : Type v} (read : ℤ → V) where
  -- The same resident intervention can replace the future of either cut.
  SameFuture : ℤ → ℤ → Type v
  SameFuture a b = (s : Loop) → read (carry s a) ≡ read (carry s b)

  Period : ℤ → Type v
  Period d = (z : ℤ) → read z ≡ read (z + d)

  at-offset : (a b : ℤ) → Period (b - a) → SameFuture a b
  at-offset a b periodic s = cong read (carry-adds-turns s a)
    ∙ periodic (a + turns s) ∙ cong read (slide a b (turns s))
    ∙ sym (cong read (carry-adds-turns s b))

  -- To probe any chosen z, request its displacement from the actual
  -- suspended ticket. This gives a specific edit even for negative offsets.
  probe : (a z : ℤ) → Loop
  probe a z = replay (z - a)

  reach-probe : (a z : ℤ) → carry (probe a z) a ≡ z
  reach-probe a z = carry-replay (z - a) a ∙ reach a z

  paired-probe : (a b z : ℤ) → carry (probe a z) b ≡ z + (b - a)
  paired-probe a b z = carry-replay (z - a) b ∙ sym (slide a b (z - a))
                     ∙ cong (_+ (b - a)) (reach a z)

  at-probe : (a b z : ℤ) →
    read (carry (probe a z) a) ≡ read (carry (probe a z) b) →
    read z ≡ read (z + (b - a))
  at-probe a b z h = sym (cong read (reach-probe a z)) ∙ h ∙ cong read (paired-probe a b z)

  periodic : (a b : ℤ) → SameFuture a b → Period (b - a)
  periodic a b h z = at-probe a b z (h (probe a z))

  distinguish : (a b z : ℤ) → (read z ≡ read (z + (b - a)) → ⊥) →
    read (carry (probe a z) a) ≡ read (carry (probe a z) b) → ⊥
  distinguish a b z fails same = fails (at-probe a b z same)

  -- For set-valued observations, the two tests are equivalent as types.
  -- The two constructive maps above apply to higher-valued readouts too.
  suffix-criterion : isSet V → (a b : ℤ) → SameFuture a b ≃ Period (b - a)
  suffix-criterion setV a b = propBiimpl→Equiv (isPropΠ λ _ → setV _ _)
    (isPropΠ λ _ → setV _ _) (periodic a b) (at-offset a b)

zeroℤ twoℤ back-one : ℤ
zeroℤ = pos 0
twoℤ = pos 2
back-one = negsuc 0

-- Compare two schedules from ticket zero. At the cut, both permits are
-- tt and both base keys are origin. One has taken two turns. Its authored
-- remaining route compensates them, so uninterrupted runs even return the
-- same ticket. An intervention may instead pose a common new suffix.
detour : ℤ
detour = carry (replay twoℤ) zeroℤ

detour-value : detour ≡ twoℤ
detour-value = carry-replay twoℤ zeroℤ

intact : carry (replay (negsuc 1)) detour ≡ carry (replay zeroℤ) zeroℤ
intact = cong (carry (replay (negsuc 1))) detour-value ∙ carry-replay (negsuc 1) twoℤ
       ∙ sym (carry-replay zeroℤ zeroℤ)

-- At a nonnegative balance the resident returns at once. With a negative
-- balance it asks the other vat for evidence and echoes its actual reply.
continue : ℤ → P.Program Resident.Ticket origin
continue (pos n) = P.ret (pos n)
continue (negsuc _) = P.call tt P.ret

asks : P.Program Resident.Ticket origin → Bool
asks (P.ret _) = false
asks (P.call _ _) = true

current-agreement : asks (continue zeroℤ) ≡ asks (continue detour)
current-agreement = sym (cong (λ z → asks (continue z)) detour-value)

first-asks : asks (continue (carry (replay back-one) zeroℤ)) ≡ true
first-asks = cong (λ z → asks (continue z)) (carry-replay back-one zeroℤ)

second-returns : asks (continue (carry (replay back-one) detour)) ≡ false
second-returns = cong (λ z → asks (continue (carry (replay back-one) z))) detour-value
               ∙ cong (λ z → asks (continue z)) (carry-replay back-one twoℤ)

intervened-clauses-differ : continue (carry (replay back-one) zeroℤ) ≡
                           continue (carry (replay back-one) detour) → ⊥
intervened-clauses-differ same =
  false≢true (sym second-returns ∙ sym (cong asks same) ∙ first-asks)

-- The native two-port interpretation of two swaps restores every packed
-- ticket (its low bit and its payload). On the ordered history field the
-- same two raw swap letters have code 7. A boolean letter carries no
-- winding sign. These are two different instruments on an execution.
physical-loop = Port.swap ∙ Port.swap

physical-restores : (b : Bool) → subst Port.Address physical-loop b ≡ b
physical-restores b = substComposite Port.Address Port.swap Port.swap b
  ∙ cong (subst Port.Address Port.swap) (Port.rename b) ∙ Port.rename (not b) ∙ notnot b

packed-warrant-unchanged : (n : ℕ) (b : Bool) →
  Native.encode (subst Native.Ticket physical-loop (lift (n , b))) ≡ Native.pack n b
packed-warrant-unchanged n b = cong Native.encode (Native.carry physical-loop n b)
                             ∙ cong (Native.pack n) (physical-restores b)

wire-history : (Wire.clock [] ≡ 1) ×
  (Wire.clock ((0 , 0 , true) ∷ (0 , 0 , true) ∷ []) ≡ 7)
wire-history = refl , refl

-- In the grown packet the same warrant can select the original response
-- channel or the one whose address winds in reverse. A predicate on
-- selected replies must survive both actions. The full transported packet
-- includes the continuation guard witnessing that the selection is legal.
module Growth {v : Level} {V : Type v} (read : Clock.E.Grown Circle.base → V) where
  select : Bool → (x : Circle.S¹) → Circle.helix x → Channel.Frame x
  select false = Channel.old
  select true  = Channel.fresh

  view : Bool → ℤ → V
  view branch a = read (fst (snd (select branch Circle.base a)))

  after : Bool → Loop → ℤ → V
  after branch s a = read (fst (snd (subst Channel.Frame (cong W.observe s) (select branch Circle.base a))))

  moved : (branch : Bool) (s : Loop) (a : ℤ) → after branch s a ≡ view branch (carry s a)
  moved false s a = cong (λ f → read (fst (snd f))) (Channel.old-carry (cong W.observe s) a)
  moved true  s a = cong (λ f → read (fst (snd f))) (Channel.fresh-carry (cong W.observe s) a)

  module Old = Observation (view false)
  module Fresh = Observation (view true)

  Both : ℤ → ℤ → Type v
  Both a b = (branch : Bool) (s : Loop) → after branch s a ≡ after branch s b

  necessary : (a b : ℤ) → Both a b → Old.Period (b - a) × Fresh.Period (b - a)
  necessary a b h =
    Old.periodic a b (λ s → sym (moved false s a) ∙ h false s ∙ moved false s b) ,
    Fresh.periodic a b (λ s → sym (moved true s a) ∙ h true s ∙ moved true s b)

  sufficient : (a b : ℤ) → Old.Period (b - a) × Fresh.Period (b - a) → Both a b
  sufficient a b (old , _) false s = moved false s a ∙ Old.at-offset a b old s ∙ sym (moved false s b)
  sufficient a b (_ , new) true  s = moved true  s a ∙ Fresh.at-offset a b new s ∙ sym (moved true  s b)

  growth-criterion : isSet V → (a b : ℤ) → Both a b ≃ (Old.Period (b - a) × Fresh.Period (b - a))
  growth-criterion setV a b = propBiimpl→Equiv (isPropΠ λ _ → isPropΠ λ _ → setV _ _)
    (isProp× (isPropΠ λ _ → setV _ _) (isPropΠ λ _ → setV _ _)) (necessary a b) (sufficient a b)

-- A concrete guarded policy accepts every old channel. At entry both
-- fresh-channel cases also return. A replacement suffix exposes the
-- otherwise latent difference on just the newly admitted channel.
guard : Clock.E.Grown Circle.base → Bool
guard (inl _) = false
guard (inr z) = asks (continue (- z))

module GrowingGuard = Growth guard

fresh-decision : (z : ℤ) → GrowingGuard.view true z ≡ asks (continue z)
fresh-decision z = cong (λ v → asks (continue v)) (cong (-_) (Channel.mirror-base z) ∙ -Involutive z)

all-old-edits-agree : (s : Loop) → GrowingGuard.after false s zeroℤ ≡ GrowingGuard.after false s detour
all-old-edits-agree s = GrowingGuard.moved false s zeroℤ ∙ sym (GrowingGuard.moved false s detour)

fresh-at-cut-agrees : GrowingGuard.view true zeroℤ ≡ GrowingGuard.view true detour
fresh-at-cut-agrees = fresh-decision zeroℤ ∙ current-agreement ∙ sym (fresh-decision detour)

fresh-edit-obstruction : GrowingGuard.Both zeroℤ detour → ⊥
fresh-edit-obstruction same = false≢true
  (sym second-returns ∙ sym (decision detour) ∙ sym (same true s) ∙ decision zeroℤ ∙ first-asks)
  where
  s = replay back-one
  decision : (a : ℤ) → GrowingGuard.after true s a ≡ asks (continue (carry s a))
  decision a = GrowingGuard.moved true s a ∙ fresh-decision (carry s a)
