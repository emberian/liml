{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandlerFusionExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import InteractionMachine using (Live; offer; react; module Cuts; module Install)
import ResidentProtocol as RP
import InteractionHandler as H
import InteractionHandlerFusion as Fusion

-- The resident publishes the disposition of its last request. A new
-- answer changes both its world and its next visible disposition.
Source : RP.Signature ℓ-zero ℓ-zero ℓ-zero
Source .RP.Signature.World = Bool
Source .RP.Signature.Command _ = Bool
Source .RP.Signature.Answer _ _ = Bool
Source .RP.Signature.next _ _ a = a

resident : (s : Bool) → Live Source s
offer (resident s) = s
react (resident s) a = resident a

data Claim : Type where permit veto : Claim
verdict : Claim → Bool
verdict permit = true
verdict veto = false

-- A new middle ticket starts a conversation with a donor. Its proof
-- certifies the particular answer required by the named claim.
module Middle = H.Growth Source (λ _ _ → Claim) (λ _ _ t a → verdict t ≡ a)

-- The outer vat admits ordinary middle answers or opens a sealed query.
-- An untrusted seal can request a named middle claim. Direct disposition
-- and settlement of a pending claim both require a trusted seal.
Voucher : (w : Middle.Stage) (o : RP.Signature.Command Middle.expanded w) (seal : Bool) →
          RP.Signature.Answer Middle.expanded w o → Type
Voucher (Middle.screen s) o seal (inl _) = seal ≡ true
Voucher (Middle.screen s) o seal (inr _) = Unit
Voucher (Middle.owing s o t) _ seal _ = seal ≡ true

module Outside = H.Growth Middle.expanded (λ _ _ → Bool) Voucher
Top = Outside.expanded
module T = Cuts {S = Top}
module O = H.Run Outside.adapt

initial-cut = Outside.screen (Middle.screen false)
middle = Middle.view (resident false)
layered : Live Top initial-cut
layered = Outside.view middle

untrusted-direct : (a : Bool) → Voucher (Middle.screen false) false false (inl a) → ⊥
untrusted-direct _ = false≢true

-- Observe the actual disposition or outstanding ticket at a reached cut.
data Offer : Type where
  publish : Bool → Offer
  donor : Claim → Offer
  certify : Bool → Offer
  certify-donor : Bool → Claim → Offer

observe : (w : Outside.Stage) → RP.Signature.Command Top w → Offer
observe (Outside.screen (Middle.screen _)) o = publish o
observe (Outside.screen (Middle.owing _ _ t)) _ = donor t
observe (Outside.owing (Middle.screen _) _ seal) _ = certify seal
observe (Outside.owing (Middle.owing _ _ t) _ seal) _ = certify-donor seal t

Read : Type
Read = Σ[ w ∈ Outside.Stage ] Live Top w
next-offer : Read → Offer
next-offer (w , m) = observe w (offer m)

read : ∀ {w} {m : Live Top w} → T.Prefix m → Read
read p = T.cut p , T.resume p

-- These paths have the same outer challenge and inspect its same offer.
-- The first donor can settle it directly or delegate to the veto service.
challenge : T.Prefix layered
challenge = T.event (inr true) T.here
common : next-offer (read challenge) ≡ certify true
common = refl

direct delegated : T.Prefix (T.resume challenge)
direct = T.event (inl true , refl) T.here
delegated = T.event (inr veto , tt) T.here

accepted owing : T.Prefix layered
accepted = T.append challenge direct
owing = T.append challenge delegated

early : next-offer (read accepted) ≡ publish true
early = refl
late : next-offer (read owing) ≡ donor veto
late = refl

distinct : read accepted ≡ read owing → ⊥
distinct p = false≢true (cong (λ r → is-debt (next-offer r)) p)
  where
  is-debt : Offer → Bool
  is-debt (publish _) = false
  is-debt _ = true

-- During the delegate's query, the outer vat can interrupt again. The
-- saved finite repair body is now typed at the cut containing BOTH debts.
interrupt : T.Prefix (T.resume owing)
interrupt = T.event (inr true) T.here
both : T.Prefix layered
both = T.append owing interrupt
both-due : next-offer (read both) ≡ certify-donor true veto
both-due = refl

waiting : Live Middle.expanded (Middle.owing false false veto)
waiting = Middle.pending (resident false) veto

captured = O.capture-repair waiting Outside.current (inr true) T.here
capture-reloads : O.Exec.U.run (fst captured) ≡ T.resume both
capture-reloads = snd captured

-- The final reply pays the outer voucher and proves the middle ticket's
-- negative verdict. Only then does the resident publish the new result.
settlement : T.Prefix (T.resume both)
settlement = T.event ((false , refl) , refl) T.here
paid : T.Prefix layered
paid = T.append both settlement
settled : next-offer (read paid) ≡ publish false
settled = refl

module Combined = Fusion.Compose Middle.adapt Outside.adapt
module Fused = H.Run Combined.fused
initial-memory : H.Adapter.Memory Combined.fused false initial-cut
initial-memory = Middle.screen false , Middle.current , Outside.current
fused : Live Top initial-cut
fused = Fused.mount (resident false) initial-memory

-- Replay the concrete shell replies using the single compiled adapter.
-- Its first source callback is still unfinished at the second challenge.
module Repair = Fused.Resolve (resident false) initial-memory (inr true)
module Protocol = RP.Protocol Top

short long : Protocol.Play Repair.program
short = (inl true , refl) , tt*
long = (inr veto , tt) , inr true , ((false , refl) , refl) , tt*

short-answer : Protocol.value Repair.program short .fst ≡ true
short-answer = refl
long-answer : Protocol.value Repair.program long .fst ≡ false
long-answer = refl

-- A donor can also grant the permit. Both ways of obtaining it restore
-- the same source answer, middle and outer worlds, and private memories.
via-permit : Protocol.Play Repair.program
via-permit = (inr permit , tt) , inr true , ((true , refl) , refl) , tt*

outcome : Protocol.Play Repair.program → Σ Outside.Stage (H.Adapter.Reply Combined.fused false false)
outcome p = Protocol.end Repair.program p , Protocol.value Repair.program p

same-outcome : outcome short ≡ outcome via-permit
same-outcome = refl

same-resident : read (Repair.receipt short) ≡ read (Repair.receipt via-permit)
same-resident = Repair.repaired short ∙ sym (Repair.repaired via-permit)

was-delegated : Protocol.Play Repair.program → Bool
was-delegated ((inl _ , _) , _) = false
was-delegated ((inr _ , _) , _) = true

different-histories : short ≡ via-permit → ⊥
different-histories h = false≢true (cong was-delegated h)

Permitted = Σ[ p ∈ Protocol.Play Repair.program ] Protocol.value Repair.program p .fst ≡ true
immediate-permit donor-permit : Permitted
immediate-permit = short , refl
donor-permit = via-permit , refl

different-permits : immediate-permit ≡ donor-permit → ⊥
different-permits h = different-histories (cong fst h)

pause : T.Prefix (react fused (inr true))
pause = T.event (inr veto , tt) (T.event (inr true) T.here)
compiled-capture = Fused.capture-repair (resident false) initial-memory (inr true) pause
live-debts : next-offer (T.cut pause , Fused.Exec.U.run (fst compiled-capture)) ≡ certify-donor true veto
live-debts = cong (λ m → observe (T.cut pause) (offer m)) (snd compiled-capture)

-- Hand that captured body directly to the two separate vats. The
-- resident at the cut with both obligations is the same after reloading.
resume-in-layers : Install.prefix Top (fst compiled-capture) (λ _ → Combined.nested) ≡ T.resume pause
resume-in-layers = sym (Combined.residual (fst compiled-capture)) ∙ snd compiled-capture

-- Fusion preserves the entire resumed resident over its reached world,
-- including checkpoints taken inside a callback before the source advances.
mounts : fused ≡ layered
mounts = Combined.mounts (resident false) Middle.current Outside.current

replay : T.Prefix layered → T.Prefix fused
replay = subst T.Prefix (sym mounts)

same-cut-and-resident : (p : T.Prefix layered) → read (replay p) ≡ read p
same-cut-and-resident p i = read {m = mounts i} (subst-filler T.Prefix (sym mounts) p (~ i))

same-saved-body : read (replay both) ≡ (T.cut both , O.Exec.U.run (fst captured))
same-saved-body = same-cut-and-resident both ∙ (λ i → T.cut both , capture-reloads (~ i))

still-distinct : read (replay accepted) ≡ read (replay owing) → ⊥
still-distinct h = distinct (sym (same-cut-and-resident accepted) ∙ h ∙ same-cut-and-resident owing)
