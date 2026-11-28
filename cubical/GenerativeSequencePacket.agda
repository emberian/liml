{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequencePacket where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationDispatch
import GenerativeObservationSequence as Q
import GenerativeObservationPorts
import GenerativeSequenceRun
import GenerativeSequenceReceipt
import AuthoredNormalizationPath
import RequestConversion

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module Ports = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; gate; module Installed; module M)
  module Sem = GenerativeSequenceRun.Model Addr K T Answers using (module M; Environment; supply; module Installed)
  private module Input = GenerativeObservationDispatch.Model Addr K T Answers using (value)
  private module Law = AuthoredNormalizationPath.Model K T using (route)

  module Installed (table : Ports.M.Installation) where
    module Out = Ports.Installed table using (F; To; compile; plays; module R)
    private module In = Sem.Installed table using (run; module P)
    private module At = Sem.M.Installed table using (route)
    private module D = Sem.M.D
    private module W = Sem.M.W
    private module C = RequestConversion.At Ports.Port Out.F Ports.gate using (Payload; enact)
    open Ports using (place)

    module Open {Γ} (s : G.Tel Γ) (c : K) where
      record Origin : Type ℓ where
        constructor seal
        field
          text : Q.Source Addr s
          paid-scope : Sem.Environment s
      open Origin public
      wire : Origin → GenerativeSequenceReceipt.Wire Addr Γ
      wire o = GenerativeSequenceReceipt.archive (text o)

      first : Q.Source Addr s → O.Frame Addr s
      first (Q.finish f) = f
      first (Q.followed f _) = f

      key : Origin → L.Term Γ L.key
      key o = O.Operand.key (O.Frame.head (first (text o)))

      address : Origin → Interval → K
      address o i = Law.route (key o) (fst (paid-scope o)) i

      Payload = C.Payload (place c) (λ _ → Sem.M.Paid)
      resident : Origin → Out.To (place c)
      resident o = Out.compile (In.run (text o) (paid-scope o) c)

      -- Copy the actual first command and leave its co-dependent callback
      -- live. A later method permit and a later ordinary reply are both
      -- supplied by the receiving vat.
      packet : (o : Origin) → Payload (place (address o i0))
      packet (seal (Q.finish (O.ask p route)) (ρ , η)) =
        snd (Input.value p ρ η) , (λ _ → place k) , (λ { (t , h) → Out.compile (branch t h) })
        where
        k = D.eval (O.Operand.key p) ρ
        branch : (t : T) → Answers k t → In.P.Program (λ _ → Sem.M.Paid) k
        branch t h = At.route route (D.extend ρ t)
          (W.extendW {s = s} {A = G.reply (O.Operand.key p)} η h) k
      packet (seal (Q.followed (O.ask p route) rest) e@(ρ , η)) =
        snd (Input.value p ρ η) , (λ _ → place k) , (λ { (t , h) → Out.compile (branch t h) })
        where
        k = D.eval (O.Operand.key p) ρ
        branch : (t : T) → Answers k t → In.P.Program (λ _ → Sem.M.Paid) k
        branch t h = In.P.bind
          (At.route route (D.extend ρ t) (W.extendW {s = s} {A = G.reply (O.Operand.key p)} η h) k)
          (λ x p → In.run rest (Sem.supply s e p) x)

      enacted : (o : Origin) → C.enact {x = place c} {q = place (address o i0)} {A = λ _ → Sem.M.Paid} (packet o) ≡ resident o
      enacted (seal (Q.finish (O.ask (O.pay k u kd ud) r)) (ρ , η)) = refl
      enacted (seal (Q.followed (O.ask (O.pay k u kd ud) r) rest) (ρ , η)) = refl

      source-plays : (o : Origin) → In.P.Play (In.run (text o) (paid-scope o) c) ≃
        Out.R.Play (C.enact {x = place c} {q = place (address o i0)} {A = λ _ → Sem.M.Paid} (packet o))
      source-plays o = Out.plays (In.run (text o) (paid-scope o) c) ∙ₑ
        invEquiv (pathToEquiv (cong Out.R.Play (enacted o)))

      packets : (o : Origin) (i : Interval) → Payload (place (address o i))
      packets o i = transport-filler (λ j → Payload (place (address o j))) (packet o) i
