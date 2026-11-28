{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedArrival where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; isEquiv; fiber; equivCtr; equivCtrPath)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Unit.Properties using (isContrUnit)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.HITs.S1.Base using (S¹; basedΩS¹≡ℤ)
import GenerativeReflectedRequest as Code
import GenerativeReflectedReceiptHole as Hole
import GenerativeReflectedWorlds as Worlds

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module C = Code.For Atom Edge using (Request)
  private module F = Hole.For Atom Edge using (module At; module R)
  private module W = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module M; Receipt)
  private module M = Hole.Model Atom Edge K Ticket Answers policy point edge using (module At)

  module At {Ω : F.R.Con} (f : C.Request Ω) (γ : W.M.Env Ω) where
    private module D = C.Request f using (key; warrant)
    private module H = F.At f using (inbox; required)
    private module T = M.At f using (clock)
    Receipt = W.Receipt (W.M.val-key D.key γ)
    Guard : Receipt → Type m
    Guard t = W.M.El H.required (γ , t)

    -- A receipt can change over the exact same stored image and key.
    -- Replay on that line still has an observable action on its payment.
    replay : ∀ {u v : Receipt} → Guard u → u ≡ v → Guard v
    replay p c = fst (T.clock (λ i → γ , c i)) p

    action : ∀ {u v : Receipt} (p : Guard u) (c : u ≡ v) → replay p c ≡ p ∙ c
    action p c = fromPathP {A = λ i → Guard (c i)} (compPath-filler p c)

    -- Fixing the old payment makes actual arrival paths equivalent to
    -- possible new payments. Fixing the new payment as well leaves a
    -- contractible space of pairs (arrival path, compatibility proof).
    orbit : ∀ {u v : Receipt} (p : Guard u) → (u ≡ v) ≃ Guard v
    orbit {u} {v} p = replay p , subst isEquiv (funExt (λ c → sym (action p c))) (snd (compPathlEquiv p))

    compatible : ∀ {u v : Receipt} (p : Guard u) (q : Guard v) → isContr (fiber (replay p) q)
    compatible p q = equivCtr (orbit p) q , equivCtrPath (orbit p) q

-- Even with one raw key and one raw ticket, every integer occurs as
-- the replayed payment at precisely the same four-field frame.
module Circle {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module F = Hole.For Atom Edge using (module R)
  private module C = Code.For Atom Edge using (Request)
  private module W = Worlds.Model Atom Edge Unit Unit (λ _ _ → S¹) (λ _ _ → tt) (λ _ → tt) (λ _ _ _ → refl) using (module M)
  private module M = Model Atom Edge Unit Unit (λ _ _ → S¹) (λ _ _ → tt) (λ _ → tt) (λ _ _ _ → refl) using (module At)
  module At {Ω : F.R.Con} (f : C.Request Ω) (γ : W.M.Env Ω) where
    private module D = C.Request f using (warrant)
    private module A = M.At f γ using (Guard; orbit; replay; compatible)
    saved = W.M.val D.warrant γ
    private
      phases : (Σ Unit (λ _ → S¹)) ≃ S¹
      phases = Σ-contractFst isContrUnit
    windings : (saved ≡ saved) ≃ ℤ
    windings = congEquiv phases ∙ₑ pathToEquiv (basedΩS¹≡ℤ (fst phases saved))
    report : (p : A.Guard saved) → A.Guard saved ≃ ℤ
    report p = invEquiv (A.orbit p) ∙ₑ windings
      where open import Cubical.Foundations.Equiv using (invEquiv)
    recover : (p : A.Guard saved) (z : ℤ) → isContr (fiber (λ c → fst (report p) (A.replay p c)) z)
    recover p z = equivCtr chain z , equivCtrPath chain z
      where chain = A.orbit p ∙ₑ report p
