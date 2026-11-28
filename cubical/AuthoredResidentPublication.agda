{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentPublication where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as A
import AuthoredResidentScope as S
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationSource as Lex
import InternalOperationResident as Resident
open Resident.Example using (module M; module P; R)
open S using (Scope; Block; Result; Output; row; root; op; push₂; Fields; module Row)

-- The client of an effectful producer gets one operation address and its
-- suggested argument. Private questions in the producer create no free
-- variables in the client. The published method retains all those answers.
supply : ∀ {n} → F.Expr n → F.Subst (suc n) n
supply a F.here = a
supply a (F.there x) = F.ref x

skip : ∀ {n} → F.Subst n (suc (suc n))
skip x = F.ref (F.there (F.there x))

publish : ∀ {p k n} → F.Producer n → Block p (suc k) (suc n) → Block p k n
publish (F.offer s d a m) c = S.local s d (S.method m) (S.sub (supply a) c)
publish (F.askP q t) c = S.ask q (publish t (S.sub (F.liftS skip) c))
publish (F.ifP e t f) c = S.ifB e (publish t c) (publish f c)

-- This dependent offer names its descriptor shape as well as its resident.
-- Forgetting the shape at the root recovers the existing first-class driver.
record Offer (T : Row.Row) : Type where
  constructor offered
  field
    shape : F.Mode
    captured suggested : Bool
    body : O.One.Method (Row.sig T) (op shape captured)
open Offer

produce : ∀ {k n} (γ : Scope k) → F.Producer n → F.Env n →
  (w : Bool) → Row.P.Program (row γ) (λ _ → Offer (row γ)) w
produce γ (F.offer F.scalar key a m) ρ w = RP.Protocol.ret (offered F.scalar d arg
  (λ u x → S.bringP γ (M.Driver.method (A.driver F.scalar ρ d arg m w) u x)))
  where
  d = F.read key ρ
  arg = F.read a ρ
produce γ (F.offer F.packet key a m) ρ w = RP.Protocol.ret (offered F.packet d arg
  (λ u x → S.bringP γ (M.Driver.method (A.driver F.packet ρ d arg m w) u x)))
  where
  d = F.read key ρ
  arg = F.read a ρ
produce γ (F.askP c t) ρ w = RP.Protocol.call (S.Request.command q)
  (λ x → produce γ t (push₂ (S.Request.fields q x) ρ) _)
  where q = S.physical γ w (A.request c ρ)
produce γ (F.ifP e t f) ρ w = F.choose (F.read e ρ) (produce γ t ρ w) (produce γ f ρ w)

driver : (w : Bool) → Offer R → M.Driver R w
driver w (offered s d a m) = M.driver (A.descriptor s d) m (A.argument s d w a)

driver-exact : ∀ {n} (t : F.Producer n) ρ w →
  P.bind (produce root t ρ w) (λ z o → P.ret (driver z o)) ≡ A.meaningP t ρ w
driver-exact (F.offer F.scalar d a m) ρ w = refl
driver-exact (F.offer F.packet d a m) ρ w = refl
driver-exact (F.askP c t) ρ w i = P.call (A.request c ρ)
  (λ x → driver-exact t (A.post ρ x) (fst (A.request c ρ)) i)
driver-exact (F.ifP e t f) ρ w with F.read e ρ
... | true = driver-exact t ρ w
... | false = driver-exact f ρ w

use : ∀ {p k n} (γ : Scope k) (r : Result p) → Block p (suc k) (suc n) → F.Env n →
  (w : Bool) → Offer (row γ) → Row.P.Program (row γ) (Output r) w
use γ r c ρ w (offered s d a m) = O.One.close (Row.sig (row γ)) (op s d) m
  (S.Machine.run (S.extend γ s d) r c (F.push a ρ) w)

private
  supplied : ∀ {n} (a : F.Expr n) ρ → F.pull (supply a) ρ ≡ F.push (F.read a ρ) ρ
  supplied a ρ = funExt λ { F.here → refl ; (F.there x) → refl }

  skipped : ∀ {n} (ρ : F.Env n) h a →
    F.pull (F.liftS skip) (F.push a (push₂ h ρ)) ≡ F.push a ρ
  skipped ρ h a = F.read-lift skip a (push₂ h ρ)

  private-answers : ∀ {p k n} (γ : Scope k) (r : Result p) (c : Block p (suc k) (suc n)) ρ h w v →
    use γ r (S.sub (F.liftS skip) c) (push₂ h ρ) w v ≡ use γ r c ρ w v
  private-answers γ r c ρ h w (offered s d a m) = cong (O.One.close (Row.sig (row γ)) (op s d) m)
    (S.splice (S.extend γ s d) r (F.liftS skip) c (F.push a (push₂ h ρ)) w ∙
     cong (λ δ → S.Machine.run (S.extend γ s d) r c δ w) (skipped ρ h a))

-- Factorization through the live offer for every multi-call lexical client.
-- A private prefix can change which operation, method and argument are
-- chosen. The continuation runs at the cut where that producer returned.
publish-exact : ∀ {p k n} (γ : Scope k) (r : Result p) (t : F.Producer n) (c : Block p (suc k) (suc n)) ρ w →
  S.Machine.run γ r (publish t c) ρ w ≡ Row.P.bind (row γ) (produce γ t ρ w) (use γ r c ρ)
publish-exact γ r (F.offer F.scalar key arg m) c ρ w = cong (O.One.close (Row.sig (row γ)) (op F.scalar d) _)
  (S.splice (S.extend γ F.scalar d) r (supply arg) c ρ w ∙
   cong (λ δ → S.Machine.run (S.extend γ F.scalar d) r c δ w) (supplied arg ρ))
  where d = F.read key ρ
publish-exact γ r (F.offer F.packet key arg m) c ρ w = cong (O.One.close (Row.sig (row γ)) (op F.packet d) _)
  (S.splice (S.extend γ F.packet d) r (supply arg) c ρ w ∙
   cong (λ δ → S.Machine.run (S.extend γ F.packet d) r c δ w) (supplied arg ρ))
  where d = F.read key ρ
publish-exact γ r (F.askP q t) c ρ w i = RP.Protocol.call (S.Request.command req) λ x →
  let h = S.Request.fields req x
      δ = push₂ h ρ
      z = S.Ops.dest (row γ) w (S.Request.command req) x
  in (publish-exact γ r t (S.sub (F.liftS skip) c) δ z ∙
     cong (Row.P.bind (row γ) (produce γ t δ z))
       (funExt λ u → funExt (private-answers γ r c ρ h u))) i
  where req = S.physical γ w (A.request q ρ)
publish-exact γ r (F.ifP e t f) c ρ w with F.read e ρ
... | true = publish-exact γ r t c ρ w
... | false = publish-exact γ r f c ρ w

compile-publication : ∀ {p k n} (γ : Scope k) (r : Result p) (t : F.Producer n) (c : Block p (suc k) (suc n)) ρ w →
  Lex.compile (S.Written.run γ r (publish t c) ρ w) ≡ Row.P.bind (row γ) (produce γ t ρ w) (use γ r c ρ)
compile-publication γ r t c ρ w = S.exact γ r (publish t c) ρ w ∙ publish-exact γ r t c ρ w
