{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Bool using (Bool; false; not; notnot; not≢const)
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import TwoPort as Port
import ResidentLanguage
import GenerativeRequestAdmission as Scope
import GenerativeAnnotatedAdmission as Call
import GenerativeAnnotatedArchive as Archive

Ticket = Unit* {ℓ-suc ℓ-zero}
Address : Port.TwoPort → Type₁
Address k = Lift {j = ℓ-suc ℓ-zero} (Port.Address k)
Reply : Port.TwoPort → Type₁
Reply k = Σ Ticket (λ _ → Address k)

private
  module P = ResidentLanguage.Machine.P Port.TwoPort Reply (λ _ q → q) using (ret)

module Receiver = Archive.Model.At Port.TwoPort Ticket (λ k _ → Address k)
  Reply (λ k → idEquiv (Reply k)) Scope.cut Scope.valid Port.standard Reply (λ k v → P.ret v)
  using (World; Stored; store; module Park; open-wire)

world : Receiver.World
world = ((tt* , Port.standard , tt*) , Port.standard , tt*) , tt* , lift false

-- Both lexical keys denote the standard port in this world. The raw
-- checker still distinguishes their warrants before opening the image.
saved : Receiver.Stored
saved = Receiver.store (Call.wire Call.origin) Call.receipt world

module Run = Receiver.Park saved using (restored; restored-wire; observed; reflects-clock; at-normal; grant-at; carries-grant;
  incoming; reread; incoming-at-park)

same-annotations : Run.restored Port.swap ≡ Run.restored refl
same-annotations = Run.restored-wire Port.swap ∙ sym (Run.restored-wire refl)

-- Same code and equal final port, but comparing the two clocks observed
-- in the resumed resident would force the address swap to fix false.
distinct-resumed-clocks : Run.observed Port.swap ≡ Run.observed refl → ⊥
distinct-resumed-clocks same = not≢const false
  (sym (Port.rename false) ∙ cong (λ p → subst Port.Address p false) (Run.reflects-clock Port.swap refl same)
    ∙ substRefl {B = Port.Address} {x = Port.standard} false)

-- Project the warrant that the receiving vat actually sees. It changes
-- on the swap even though the lexical image and both endpoints agree.
private
  address : (k : Port.TwoPort) → Reply k → Port.Address k
  address _ r = lower (snd r)

  issued : Reply Port.standard
  issued = Run.at-normal

  route-address : Port.standard ≡ Port.standard → Bool
  route-address p = address Port.standard (Run.grant-at p)

  follows : (p : Port.standard ≡ Port.standard) →
    route-address p ≡ subst Port.Address p (address Port.standard issued)
  follows p = cong (address Port.standard) (Run.carries-grant p) ∙ sym (substCommSlice Reply Port.Address address p issued)

distinct-warrants : route-address Port.swap ≡ route-address refl → ⊥
distinct-warrants same = not≢const b (sym (Port.rename b) ∙ sym (follows Port.swap) ∙
  same ∙ follows refl ∙ substRefl {B = Port.Address} {x = Port.standard} b)
  where b = address Port.standard issued

-- Fix the independent far-end answer too. The reply delivered to the
-- suspended source continuation depends on which of the two paths ran.
distinct-callback-inputs : (v : Reply Port.standard) →
  Run.incoming Port.swap v ≡ Run.incoming refl v → ⊥
distinct-callback-inputs v same = not≢const b (sym reverse-swap ∙ sym (reads Port.swap) ∙
  cong (λ r → address Port.standard (Run.reread r)) same ∙ reads refl ∙
  substRefl {B = Port.Address} {x = Port.standard} b)
  where
  b = address Port.standard v

  reverse-swap : subst Port.Address (sym Port.swap) b ≡ not b
  reverse-swap = cong (subst Port.Address (sym Port.swap)) (sym (Port.rename (not b) ∙ notnot b))
    ∙ subst⁻Subst Port.Address Port.swap (not b)

  reads : (p : Port.standard ≡ Port.standard) →
    address Port.standard (Run.reread (Run.incoming p v)) ≡ subst Port.Address (sym p) b
  reads p = cong (address Port.standard) (Run.incoming-at-park p v) ∙
    sym (substCommSlice Reply Port.Address address (sym p) v)
