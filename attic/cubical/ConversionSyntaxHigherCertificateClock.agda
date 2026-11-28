{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherCertificateClock where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; _+_; 0≢1-ℤ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as C
import ReflectedWinding
import ConversionLambdaNormal
import ConversionLambdaCertificates
import ConversionSyntaxHigher
import ConversionSyntaxOperandsExecution

module H = ConversionSyntaxHigher.Over Unit (λ _ _ → Unit)
module S = H.S
module Src = H.P.Src
module L = H.L
module T = H.T
module N = ConversionLambdaNormal.For H.Base H.Op
module Cvt = ConversionLambdaCertificates.For H.Base H.Op

-- In this ground a clock name indexes an actual family of reply tickets.
clock : H.P.O.Ground ℓ-zero
clock = record { World = C.S¹ ; Ticket = C.helix ; policy = λ _ q → q
               ; point = λ _ → C.base ; edge = λ _ _ _ → C.loop }

module Here = ReflectedWinding.Routes C.helix S.empty tt*
module Named = ReflectedWinding.Routes C.helix (S.names S.empty) (tt* , C.base)
module B = H.P.For ℓ-zero
module At = B.At clock
module R = At.Srun
module P = R.L.P
module VM = ConversionSyntaxOperandsExecution.Over.At Unit (λ _ _ → Unit) ℓ-zero clock

Result = S.name (S.names S.empty)
Job = H.Pg S.empty Here.origin Result
Frame = L.ε L.▻ (Job L.⇒ Job)

-- Each quoted resident takes the clock round a full turn before returning
-- a reflected key. Its caller supplies the open higher-order argument.
packet : C.S¹ → Src.Code S.empty Here.origin Result
packet q = Src.cross Here.origin Here.turn
  (Src.returnᶜ (S.inst (S.key (Named.embed q)) (S.plug Here.origin)))

use : C.S¹ → T.Term Frame Job
use q = T.app (T.var L.top) (T.con (H.quoteᵒ (packet q)))

-- The two terms have different constructors in their functions' heads.
redex direct : T.Term Frame Job
direct = use C.base
redex = T.app (T.lam (T.var L.top)) direct
module Receipt = Cvt.Between redex direct

section : C.S¹ → N.Nf Frame Job
section q = N.nf (use q)

plan : N.Nf Frame Job → H.P.Plan S.empty Here.origin Result
plan n = H.Staging.eval (N.embed n) (tt* , λ p → p)

-- Read the next named port or the returned clock. Clock crossings can
-- always be acknowledged; a query stops here before any ticket is needed.
port : ∀ {x} → P.Program (λ _ → C.S¹) x → C.S¹
port (P.ret q) = q
port (P.call (R.travel _ _) next) = port (next tt*)
port (P.call (R.query _ (q , _)) _) = q

observe : N.Nf Frame Job → C.S¹
observe n = port (At.perform (plan n) tt*)

retract : (q : C.S¹) → observe (section q) ≡ q
retract = Named.retract

route : (k : ℤ) → N.nf redex ≡ N.nf direct
route k = cong section (C.intLoop k)

read-path : redex T.≈ direct → N.nf redex ≡ N.nf direct
read-path = Cvt.itinerary {t = redex} {u = direct}

abstract
  receipt : ℤ → redex T.≈ direct
  receipt k = Receipt.record-path (route k)

  replay : (k : ℤ) → read-path (receipt k) ≡ route k
  replay k = Receipt.replay-path (route k)

receipt-clock : (k : ℤ) → cong observe (read-path (receipt k)) ≡ C.intLoop k
receipt-clock k = cong (cong observe) (replay k)
                ∙ (λ i j → retract (C.intLoop k j) i)

Ticket : N.Nf Frame Job → Type₀
Ticket n = R.M.El (S.reply (S.last {Γ = S.empty})) (tt* , observe n)

-- Any signed receipt adds its winding to a previously held reply ticket.
carry : (k z : ℤ) → subst Ticket (read-path (receipt k)) z ≡ z + k
carry k z = cong (λ p → subst C.helix p z) (receipt-clock k)
  ∙ sym (cong (subst C.helix (C.intLoop k)) (C.windingℤLoop z))
  ∙ sym (substComposite C.helix (C.intLoop z) (C.intLoop k) (pos 0))
  ∙ C.winding-hom (C.intLoop z) (C.intLoop k)
  ∙ cong₂ _+_ (C.windingℤLoop z) (C.windingℤLoop k)

records-distinguish : ∀ {k j} → receipt k ≡ receipt j → k ≡ j
records-distinguish {k} {j} eq =
    sym (C.windingℤLoop k)
  ∙ cong C.winding (sym (receipt-clock k)
       ∙ cong (λ e → cong observe (read-path e)) eq ∙ receipt-clock j)
  ∙ C.windingℤLoop j

zero≠turn : receipt (pos 0) ≡ receipt (pos 1) → ⊥
zero≠turn eq = 0≢1-ℤ (records-distinguish {k = pos 0} {j = pos 1} eq)

-- The same measurement factors through the typed register machine, for
-- every normal supplied by the caller, including the entire clock path.
compiled-port : N.Nf Frame Job → C.S¹
compiled-port n = port (VM.run (B.compile-plan (plan n)) tt*)

compiled-agrees : (n : N.Nf Frame Job) → compiled-port n ≡ observe n
compiled-agrees n = cong port
  (VM.adequate (B.compile-plan (plan n)) tt* ∙ At.compile-exact (plan n) tt*)

compiled-retract : (q : C.S¹) → compiled-port (section q) ≡ q
compiled-retract q = compiled-agrees (section q) ∙ retract q

MachineTicket : N.Nf Frame Job → Type₀
MachineTicket n = C.helix (compiled-port n)

coordinate : (n : N.Nf Frame Job) → MachineTicket n → Ticket n
coordinate n = subst C.helix (compiled-agrees n)

compiled-carry : (k : ℤ) (z : MachineTicket (N.nf redex)) →
  coordinate (N.nf direct) (subst MachineTicket (read-path (receipt k)) z)
    ≡ coordinate (N.nf redex) z + k
compiled-carry k z =
  sym (substCommSlice MachineTicket Ticket coordinate (read-path (receipt k)) z)
  ∙ carry k (coordinate (N.nf redex) z)
