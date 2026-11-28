{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestDelivery where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaEquations as E
import PureLambdaStructure as S
import PureLambdaSubstitutions as N
import PureLambdaSoundness as P
open import GenerativeTelescope
import GenerativeTelescopeSubstitution as T
import GenerativeReadback as R
import GenerativeNormalSubstitution as M
import GenerativeRequestReceiver as Receiver
import GenerativeRequestSubstitution as F
open Receiver using (Operands; frame)

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- A completed call writes the newly selected destination together with
-- the ticket its callback produced. Both can depend on the received reply.
Result : L.Ctx → Type
Result Γ = L.Nf Γ L.key × L.Nf Γ L.ticket

private
  plug : L.Nf Γ L.ticket → L.Nf (Γ L.▻ L.ticket) a → L.Nf Γ a
  plug x b = L.nf (L.substT (L.single (L.embed x)) (L.embed b))

deliver : Operands Γ → L.Nf Γ L.ticket → Result Γ
deliver (frame k w d c) x = plug x d , plug x c

Fits : Tel Γ → Result Γ → Type
Fits t (k , w) = Has t name (L.embed k) × Has t (reply (L.embed k)) (L.embed w)

-- An archived permit is one possible argument. A different reply at
-- this key may yield a different continuation destination and ticket.
module Accepted {t : Tel Γ} (v : Valid t) (d : Operands Γ) (r : Receiver.At.Receipt t d)
                (x : L.Nf Γ L.ticket) (typed : Has t (reply (L.embed (Operands.key d))) (L.embed x)) where
  module At = Receiver.At t d
  open Operands d
  open At.Receipt r

  chosen = L.substT (L.single (L.embed x)) (L.embed destination)

  fits : Fits t (deliver d x)
  fits = target , conv (eq-reply (P.normalizes chosen)) (replyF target)
    (R.readback v (T.singleHas typed checked-callback))
    where
    target : Has t name (L.embed (plug x destination))
    target = R.readback v (T.singleHas typed checked-destination)

  -- Running the same response in a fitted receiver uses the transported
  -- argument's typing derivation at the transported, normalized key.
  module Moved {u : Tel Δ} (w : Valid u) (f : M.Map t u) where
    σ = N.writeSub (M.code f)
    module To = F.Reopen w f d r
    key-at-target = L.substT σ (L.embed key)
    argument : Has u (reply (L.embed (Operands.key (F.move f d)))) (L.embed (N.act (M.code f) x))
    argument = conv (eq-reply (P.normalizes key-at-target)) (replyF new-key)
      (M.call {A = reply (L.embed key)} {n = x} f w typed)
      where
      new-key : Has u name (L.embed (L.nf key-at-target))
      new-key = M.call {A = name} {n = key} f w checked-key

-- The beta-substitution square specializes the actually observed reply.
-- Its normalization square identifies both program outputs, without
-- equating their carried typing proofs or external clock paths.
private
  single-eq : {t u : L.Term Γ L.ticket} → t L.≈ u →
    ∀ {a} (v : L.Var (Γ L.▻ L.ticket) a) → L.single t v L.≈ L.single u v
  single-eq e L.vz = e
  single-eq e (L.vs v) = L.eq-refl

  natural : (σ : L.Sub Γ Δ) (x : L.Nf Γ L.ticket) (b : L.Nf (Γ L.▻ L.ticket) a) →
    plug (L.nf (L.substT σ (L.embed x))) (L.nf (L.substT (L.liftS σ) (L.embed b)))
      ≡ L.nf (L.substT σ (L.embed (plug x b)))
  natural σ x b =
    E.nf-invariant (S.subst-eq (L.single (L.embed (L.nf sx))) (L.eq-sym (P.normalizes sb))) ∙
    E.nf-invariant (S.pointwise-subst (single-eq (L.eq-sym (P.normalizes sx))) sb) ∙
    cong L.nf (S.subst-beta σ (L.embed x) (L.embed b)) ∙
    E.nf-invariant (S.subst-eq σ (P.normalizes (L.substT (L.single (L.embed x)) (L.embed b))))
    where
    sx = L.substT σ (L.embed x)
    sb = L.substT (L.liftS σ) (L.embed b)

moved-result : {t : Tel Γ} {u : Tel Δ} → M.Map t u → Result Γ → Result Δ
moved-result f (k , w) = N.act (M.code f) k , N.act (M.code f) w

delivery-square : {t : Tel Γ} {u : Tel Δ} (f : M.Map t u) (d : Operands Γ) (x : L.Nf Γ L.ticket) →
  deliver (F.move f d) (N.act (M.code f) x) ≡ moved-result f (deliver d x)
delivery-square f (frame k w d c) x i =
  natural (N.writeSub (M.code f)) x d i , natural (N.writeSub (M.code f)) x c i

-- The square has an inhabited dependent result on its target side
-- whenever a checked receiving map and an admitted reply are available.
delivered-at-cut : {t : Tel Γ} {u : Tel Δ} (v : Valid t) (w : Valid u) (f : M.Map t u)
  (d : Operands Γ) (r : Receiver.At.Receipt t d) (x : L.Nf Γ L.ticket)
  (p : Has t (reply (L.embed (Operands.key d))) (L.embed x)) →
  Fits u (deliver (F.move f d) (N.act (M.code f) x))
delivered-at-cut v w f d r x p = Accepted.fits w (F.move f d) Reopened.receipt
  (N.act (M.code f) x) (Accepted.Moved.argument v d r x p w f)
  where
  module Reopened = F.Reopen w f d r
