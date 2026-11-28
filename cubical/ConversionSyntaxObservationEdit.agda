{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxObservationEdit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; idEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.HITs.PropositionalTruncation as Tr
import ConversionSyntax
import ConversionSyntaxObservation
import ConversionSyntaxObservationLanguage
import EditedFrontier
import ResidentProtocol as RP

module Over {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module K = ConversionSyntax.Language S
  module P = RP.Protocol S
  module E = EditedFrontier.At S
  module C = E.C
  module O = ConversionSyntaxObservation.For S
  open RP.Signature S

  -- Raw conversion derivations can carry different proof trees. Finite
  -- experiments decide their *existence* extensionally for discrete labels.
  module Source {A : K.Family} (setC : O.SetCommands A) where
    equivalent : ∀ {x} (s t : K.Script A x) → O.Preserves A (K.normal s) (K.normal t) → s K.≈ t
    equivalent s t h = K.complete s t (O.complete A setC (K.normal s) (K.normal t) h)

    observes : ∀ {x} {s t : K.Script A x} → s K.≈ t → O.Preserves A (K.normal s) (K.normal t)
    observes d = O.sound A (K.sound d)

    module _ (setA : ∀ x → isSet (A x)) where
      private module D = ConversionSyntaxObservationLanguage.For S A setC setA

      exact : ∀ {x} (s t : K.Script A x) → Tr.∥ s K.≈ t ∥₁ ≃ O.Preserves A (K.normal s) (K.normal t)
      exact s t = propBiimpl→Equiv Tr.squash₁ prop (Tr.rec prop observes) (λ f → Tr.∣ equivalent s t f ∣₁)
        where
        prop = isPropΠ λ probe → isPropΠ λ _ → D.fact (K.normal t) probe

  -- A depth limits how many operations to keep from *this* script.
  -- Each reachable prefix chooses the next installation. It can query
  -- a different family, change the result type, or intervene again.
  data Plan (A : K.Family) (x : World) : Type (ℓ-suc ℓ) where
    run : K.Script A x → Plan A x
    replace : {B : K.Family} (n : ℕ) (prefix : K.Script B x) →
      ((s : C.Trace n (K.normal prefix)) → Plan A (fst (C.after n (K.normal prefix) s))) →
      Plan A x

  execute : ∀ {A x} → Plan A x → P.Program A x
  execute (run script) = K.normal script
  execute (replace n host donors) = E.edit n (K.normal host) (λ s → execute (donors s))

  -- Compile only the retained calls. If the host blocks after the cut,
  -- its blocked continuation is absent from the resulting conversion.
  retain : ∀ {A B : K.Family} {x} (n : ℕ) (p : P.Program B x) →
      ((s : C.Trace n p) → K.Script A (fst (C.after n p s))) → K.Script A x
  retain zero p k = k _
  retain (suc n) (P.ret _) k = k _
  retain (suc n) (P.call o h) k = K.request o λ v → retain n (h v) (λ s → k (v , s))

  compile : ∀ {A x} → Plan A x → K.Script A x
  compile (run script) = script
  compile (replace n host donors) = retain n (K.normal host) (λ s → compile (donors s))

  private
    retain-correct : ∀ {A B : K.Family} {x} (n : ℕ) (p : P.Program B x)
      (src : (s : C.Trace n p) → K.Script A (fst (C.after n p s)))
      (dst : (s : C.Trace n p) → P.Program A (fst (C.after n p s)))
      (agree : (s : C.Trace n p) → K.normal (src s) ≡ dst s) →
      K.normal (retain n p src) ≡ E.edit n p dst
    retain-correct zero p src dst agree = agree _
    retain-correct (suc n) (P.ret _) src dst agree = agree _
    retain-correct (suc n) (P.call o h) src dst agree i = P.call o λ v →
      retain-correct n (h v) (λ s → src (v , s)) (λ s → dst (v , s)) (λ s → agree (v , s)) i

  compile-correct : ∀ {A x} (plan : Plan A x) → K.normal (compile plan) ≡ execute plan
  compile-correct (run _) = refl
  compile-correct (replace n host donors) = retain-correct n (K.normal host)
    (λ s → compile (donors s)) (λ s → execute (donors s)) (λ s → compile-correct (donors s))

  -- The observer may supply an archived reply from a host of a different
  -- result family. Only its command, answer, and successor cut are retained.
  offers : ∀ {A B : K.Family} {x} (n : ℕ) (p : P.Program B x) (s : C.Trace n p) →
           O.Probe A (fst (C.after n p s)) → O.Probe A x
  offers zero p s t = t
  offers (suc n) (P.ret _) s t = t
  offers (suc n) (P.call o h) (v , s) t = O.offer o v (offers n (h v) s t)

  after-edit : ∀ {A B : K.Family} {x} (setC : O.SetCommands A) (n : ℕ) (p : P.Program B x)
      (dst : (s : C.Trace n p) → P.Program A (fst (C.after n p s)))
      (s : C.Trace n p) (t : O.Probe A (fst (C.after n p s))) →
      O.Match A (E.edit n p dst) (offers n p s t) ≃ O.Match A (dst s) t
  after-edit setC zero p dst s t = idEquiv _
  after-edit setC (suc n) (P.ret _) dst s t = idEquiv _
  after-edit {A} setC (suc n) (P.call o h) dst (v , s) t =
    O.advance A setC o (λ u → E.edit n (h u) (λ s → dst (u , s))) v (offers n (h v) s t) ∙ₑ
    after-edit setC n (h v) (λ s → dst (v , s)) s t

  Inspection : ∀ {A x} (plan : Plan A x) → Type ℓ
  Inspection {A} {x} (run _) = O.Probe A x
  Inspection (replace n host donors) = Σ[ s ∈ C.Trace n (K.normal host) ] Inspection (donors s)

  flatten : ∀ {A x} (plan : Plan A x) → Inspection plan → O.Probe A x
  flatten (run _) t = t
  flatten (replace n host donors) (s , t) = offers n (K.normal host) s (flatten (donors s) t)

  Response : ∀ {A x} (plan : Plan A x) → Inspection plan → Type ℓ
  Response {A} (run script) t = O.Match A (K.normal script) t
  Response (replace n host donors) (s , t) = Response (donors s) t

  -- Running the one flattened probe against the installed program gives
  -- the same evidence as traversing every chosen cut and testing the donor.
  inspection : ∀ {A x} (setC : O.SetCommands A) (plan : Plan A x) (t : Inspection plan) →
               O.Match A (execute plan) (flatten plan t) ≃ Response plan t
  inspection setC (run _) _ = idEquiv _
  inspection setC (replace n host donors) (s , t) =
    after-edit setC n (K.normal host) (λ pre → execute (donors pre)) s (flatten (donors s) t) ∙ₑ
    inspection setC (donors s) t
