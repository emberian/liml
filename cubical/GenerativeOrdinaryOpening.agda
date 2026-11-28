{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeOrdinaryOpening where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; fiberProjEquiv; Σ-contractFst)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
import GenerativeObservationPorts
import RequestConversion

-- The same physical port operation serves any observed program whose
-- current instruction issues an ordinary request. The continuation
-- underneath may read methods, return, or issue arbitrary further calls.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module Ports = GenerativeObservationPorts.Model Addr K T Answers using (Port; place; gate; module Installed; module M)

  module Installed (table : Ports.M.Installation) where
    module Out = Ports.Installed table using (F; From; To; compile; plays; module P; module R)
    private module C = RequestConversion.At Ports.Port Out.F Ports.gate using (Payload; enact)
    private module M = Ports.M using (Paid; request; read)
    open Ports using (place)

    Ordinary : ∀ {c} → Out.From c → Type
    Ordinary (Out.P.ret _) = ⊥
    Ordinary (Out.P.call (M.read _ _) _) = ⊥
    Ordinary (Out.P.call (M.request _) _) = Unit

    module At (c : K) where
      Suspended = Σ (Out.From c) Ordinary
      Opening = Σ[ k ∈ K ] Σ[ g ∈ Out.F (place k) ] (Out.F (place k) → Out.From k)
      expose : Suspended → Opening
      expose (Out.P.ret _ , ())
      expose (Out.P.call (M.read _ _) _ , ())
      expose (Out.P.call (M.request (k , g)) f , _) = k , g , f

      issue : Opening → Suspended
      issue (k , g , f) = Out.P.call (M.request (k , g)) f , tt

      private
        restores : (z : Suspended) → issue (expose z) ≡ z
        restores (Out.P.ret _ , ())
        restores (Out.P.call (M.read _ _) _ , ())
        restores (Out.P.call (M.request _) _ , tt) = refl

      exact : Suspended ≃ Opening
      exact = isoToEquiv (iso expose issue (λ { (_ , _ , _) → refl }) restores)

      key : Suspended → K
      key z = fst (expose z)

      Payload = C.Payload (place c) (λ _ → M.Paid)

      -- At a specified key and program, a certificate retains the path
      -- identifying the issued call with that particular open program.
      -- Both the grant and the continuation may carry higher paths.
      AtKey : K → Out.From c → Type ℓ
      AtKey k p = Σ[ g ∈ Out.F (place k) ]
        Σ[ f ∈ (Out.F (place k) → Out.From k) ] (Out.P.call (M.request (k , g)) f ≡ p)

      at-key : (z : Suspended) → AtKey (key z) (fst z)
      at-key (Out.P.ret _ , ())
      at-key (Out.P.call (M.read _ _) _ , ())
      at-key (Out.P.call (M.request (k , g)) f , _) = g , f , refl

      -- Without pinning the address, ordinary programs have one opening
      -- up to all higher identifications. Pinning only the address instead
      -- recovers the *entire path space* from the issued key to the pin.
      all-keys : (p : Out.From c) → (Σ[ k ∈ K ] AtKey k p) ≃ Ordinary p
      all-keys p = isoToEquiv (iso
        (λ { (k , g , f , path) → (k , g , f) , path })
        (λ { ((k , g , f) , path) → k , g , f , path }) (λ _ → refl) (λ _ → refl))
        ∙ₑ Σ-cong-equiv-fst {B = λ z → fst z ≡ p}
          (isoToEquiv (iso issue expose restores (λ { (_ , _ , _) → refl })))
        ∙ₑ invEquiv (fiberProjEquiv (Out.From c) Ordinary p)

      private
        ordinary-prop : (p : Out.From c) → isProp (Ordinary p)
        ordinary-prop (Out.P.ret _) ()
        ordinary-prop (Out.P.call (M.read _ _) _) ()
        ordinary-prop (Out.P.call (M.request _) _) tt tt = refl

        one-opening : (p : Out.From c) (seed : Σ[ k ∈ K ] AtKey k p) → isContr (Σ[ k ∈ K ] AtKey k p)
        one-opening p seed = seed , λ u → sym (retEq e seed) ∙
          cong (invEq e) (ordinary-prop p (fst e seed) (fst e u)) ∙ retEq e u
          where e = all-keys p

      pinned : {q : K} {p : Out.From c} (h : AtKey q p) (k : K) → AtKey k p ≃ (q ≡ k)
      pinned {q} {p} h k = fiberProjEquiv K (λ j → AtKey j p) k
        ∙ₑ Σ-contractFst {B = λ z → fst z ≡ k} (one-opening p (q , h))

      encode : {k : K} {p : Out.From c} → AtKey k p → Payload (place k)
      encode {k} (g , f , _) = g , (λ _ → place k) , (λ v → Out.compile (f v))

      apply : {k : K} (z : Payload (place k)) → Out.To (place c)
      apply {k} = C.enact {x = place c} {q = place k} {A = λ _ → M.Paid}

      enact-key : {k : K} {p : Out.From c} (h : AtKey k p) → apply (encode h) ≡ Out.compile p
      enact-key (_ , _ , issued) = cong Out.compile issued

      plays-at-key : {k : K} {p : Out.From c} (h : AtKey k p) → Out.P.Play p ≃ Out.R.Play (apply (encode h))
      plays-at-key {p = p} h = Out.plays p ∙ₑ invEquiv (pathToEquiv (cong Out.R.Play (enact-key h)))

      packet : (z : Suspended) → Payload (place (key z))
      packet z = encode (at-key z)

      -- Methods and returns have no ordinary head. An arbitrary path
      -- between certified suspensions moves their genuine paid heads,
      -- including every branch of the callable continuation.
      through : {x y : Suspended} (line : x ≡ y) →
        PathP (λ i → Payload (place (key (line i)))) (packet x) (packet y)
      through line i = packet (line i)

      -- Reindex this path against the particular clock kept in a
      -- screenshot. The specified square distinguishes different clocks
      -- even when the program reached the same endpoints.
      at-clock : {x y : Suspended} (line : x ≡ y) (clock : key x ≡ key y) →
        cong key line ≡ clock → subst (λ k → Payload (place k)) clock (packet x) ≡ packet y
      at-clock {x} {y} line clock same = fromPathP (subst
        (λ p → PathP (λ i → Payload (place (p i))) (packet x) (packet y))
        same (through line))
