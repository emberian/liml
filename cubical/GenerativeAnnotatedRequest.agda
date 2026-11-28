{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedRequest where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec)
import PureLambdaNormal as L
open import GenerativeTelescope
open import GenerativeAnnotation using (ExprCode; Okay; term; inferred)
import GenerativeAnnotationCheck as Ann
import GenerativeRequestGate as Gate
import GenerativeRequestReceiver as Normal
import GenerativeRequestSource as S

record Operands (Γ : L.Ctx) : Type where
  constructor frame
  field
    key : ExprCode Γ L.key
    permit : ExprCode Γ L.ticket
    destination : ExprCode (Γ L.▻ L.ticket) L.key
    callback : ExprCode (Γ L.▻ L.ticket) L.ticket

  normal-wire : Normal.Operands Γ
  normal-wire = Normal.frame (L.nf (term key)) (L.nf (term permit))
    (L.nf (term destination)) (L.nf (term callback))

Fits : ∀ {Γ a} (T : Tel Γ) (A : Ty Γ a) → ExprCode Γ a → Type
Fits T A e = Okay T e × (inferred T e ≅ A)

module At {Γ} (T : Tel Γ) (valid : Valid T) (d : Operands Γ) where
  open Operands d
  Next = snoc T (reply (term key))
  KeyOK = Fits T name key
  WarrantOK = Fits T (reply (term key)) permit
  DestinationOK = Fits Next name destination
  CallbackOK = Fits Next (reply (term destination)) callback

  key-typed : KeyOK → Has T name (term key)
  key-typed = Ann.expected valid nameF key

  bound : KeyOK → Valid Next
  bound k = snocV valid (replyF (key-typed k))

  destination-typed : KeyOK → DestinationOK → Has Next name (term destination)
  destination-typed k = Ann.expected (bound k) nameF destination

  request-at : KeyOK → WarrantOK → DestinationOK → CallbackOK → S.Request T
  request-at k w h c = S.ask (term key) (term permit) (key-typed k)
    (Ann.expected valid (replyF (key-typed k)) permit w)
    (term destination) (term callback) (destination-typed k h)
    (Ann.expected (bound k) (replyF (destination-typed k h)) callback c)

  module Check = Gate.Gate KeyOK WarrantOK DestinationOK CallbackOK (S.Request T) request-at
  open Check public

  receive : Decision
  receive = admit (Ann.expect valid nameF key)
    (λ k → Ann.expect valid (replyF (key-typed k)) permit)
    (λ k _ → Ann.expect (bound k) nameF destination)
    (λ k _ h → Ann.expect (bound k) (replyF (destination-typed k h)) callback)

  decides : Dec Receipt
  decides = decision receive

  module N = Normal.At T normal-wire

  -- Accepting the raw redexes implies admission of their independently
  -- checked normal image, even if an ignored argument contained a computation.
  normal-reopens : Receipt → Normal.status (N.receive valid) ≡ Gate.ready
  normal-reopens r = Normal.Archive.reopens valid (Receipt.request r)
