{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool using (Bool; false; true; not)
import TwoPort as Port
import ModalCubes as Modal
open import ResidentProtocol using (Signature; module Protocol)

-- A reply supplies a real variable in the next world's environment. An
-- anonymous interface offers no port before the await. After the reply the
-- inhabitant may use that exact port in the type of its return value.
data Phase (P : Port.TwoPort) : Type₀ where
  waiting  : Phase P
  observed : Port.Address P → Phase P

State : Type₁
State = Σ Port.TwoPort Phase

Op : State → Type₀
Op (P , waiting) = Unit
Op (P , observed k) = ⊥

Reply : (x : State) → Op x → Type₀
Reply (P , waiting) tt = Port.Address P
Reply (P , observed k) ()

after : (x : State) (o : Op x) → Reply x o → State
after (P , waiting) tt k = P , observed k
after (P , observed k) ()

interface : Signature (ℓ-suc ℓ-zero) ℓ-zero ℓ-zero
Signature.World   interface = State
Signature.Command interface = Op
Signature.Answer  interface = Reply
Signature.next    interface = after

module VM = Protocol interface

-- The board after occupying the observed port; q carries the old opening
-- and a proof that q is still different from the port just taken.
Goal : State → Type₀
Goal (P , waiting) = ⊥
Goal (P , observed k) = Σ[ q ∈ Port.Address P ] Port.fill P (Modal.mark P k) q

-- No homogeneous pre-deployment constant implements the return. The
-- registered continuation is code locked by the received mark.
continue : (P : Port.TwoPort)
         → Modal.Box Port.Address (λ u → VM.Program Goal (fst u , observed (snd u))) P
continue P k = VM.ret (Port.next-open P k)

resident : (P : Port.TwoPort) → VM.Program Goal (P , waiting)
resident P = VM.call tt (continue P)

schedule : (P : Port.TwoPort) (k : Port.Address P) → VM.Play (resident P)
schedule P k = k , tt*

receipt-end : (P : Port.TwoPort) (k : Port.Address P)
            → VM.end (resident P) (schedule P k) ≡ (P , observed k)
receipt-end P k = refl

resume-β : (P : Port.TwoPort) (k : Port.Address P)
         → VM.value (resident P) (schedule P k) ≡ Port.next-open P k
resume-β P k = refl

opposite-observed : (P : Port.TwoPort) (k : Port.Address P)
                  → (VM.value (resident P) (schedule P k) .fst ≡ k) → ⊥
opposite-observed P k = VM.value (resident P) (schedule P k) .snd .snd

-- Swap the entire anonymous interface. The resident's source is a section
-- in the space of worlds, so its instruction and its open continuation give
-- a dependent path of programs. Transport the play as data over that path.
seed : Port.TwoPort → State
seed P = P , waiting

clock : seed Port.standard ≡ seed Port.standard
clock i = seed (Port.swap i)

along-clock : PathP (λ i → VM.Program Goal (clock i)) (resident Port.standard) (resident Port.standard)
along-clock i = resident (Port.swap i)

carried : (k : Bool) → VM.Play (resident Port.standard)
carried k = VM.moved-play {A = Goal} {p = resident Port.standard} {q = resident Port.standard} clock along-clock (schedule Port.standard k)

carried-mark : (k : Bool) → fst (carried k) ≡ not k
carried-mark k =
  sym (fromPathP {A = λ i → Port.Address (Port.swap i)}
         (λ i → fst (VM.receipt-path {A = Goal} {p = resident Port.standard} {q = resident Port.standard} clock along-clock (schedule Port.standard k) i))) ∙ Port.rename k

-- A returned receipt has changed its selected port while remaining a valid
-- reply to the same source. The rest of the proof still inhabits the board
-- computed from that port. An endpoint-only copy would return false.
carried-false : fst (carried false) ≡ true
carried-false = carried-mark false

carried-output : (k : Bool) → PathP
  (λ i → Goal (VM.end-path {A = Goal} {p = resident Port.standard} {q = resident Port.standard} clock along-clock (schedule Port.standard k) i))
  (Port.next-open Port.standard k)
  (VM.value (resident Port.standard) (carried k))
carried-output k = VM.value-path {A = Goal} {p = resident Port.standard} {q = resident Port.standard} clock along-clock (schedule Port.standard k)
