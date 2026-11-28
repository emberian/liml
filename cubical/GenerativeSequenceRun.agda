{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceRun where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeObservationDispatch

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = GenerativeObservationDispatch.Model Addr K T Answers using (Paid; Installation; module Installed; module W; module D)
  open M using (module D; module W; Paid)

  Environment : ∀ {Γ} → G.Tel Γ → Type ℓ
  Environment {Γ} s = Σ (D.Env Γ) (W.WEnv s)

  supply : ∀ {Γ} (s : G.Tel Γ) → Environment s → Paid → Environment (Q.output s)
  supply s (ρ , η) (k , u , h) =
    D.extend (D.extend ρ k) u ,
    W.extendW {s = G.snoc s G.name} {A = G.reply (L.var L.vz)} {ρ = D.extend ρ k} {x = u}
      (W.extendW {s = s} {A = G.name} {ρ = ρ} {x = k} η tt*) h

  module Installed (table : M.Installation) where
    module VM = M.Installed table using (start; module P)
    module P = VM.P
    Resident = P.Program (λ _ → Paid)
    head : ∀ {Γ} {s : G.Tel Γ} → O.Frame Addr s → Environment s → (c : K) → Resident c
    head f (ρ , η) = VM.start f ρ η

    run : ∀ {Γ} {s : G.Tel Γ} → Q.Source Addr s → Environment s → (c : K) → Resident c
    run (Q.finish f) e c = head f e c
    run {s = s} (Q.followed f rest) e c =
      P.bind (head f e c) (λ x paid → run rest (supply s e paid) x)

    -- The physical world reached by the play and the logical name
    -- returned in Paid become independent inputs to the next turn.
    Runs : ∀ {Γ} {s : G.Tel Γ} → Q.Source Addr s → Environment s → K → Type ℓ
    Runs (Q.finish f) e c = P.Play (head f e c)
    Runs {s = s} (Q.followed f rest) e c =
      Σ[ h ∈ P.Play p ] Runs rest (supply s e (P.value p h)) (P.end p h)
      where p = head f e c

    -- A complete sequence receipt recovers all prior calls and branch
    -- permits, including cases where two plays returned the same ticket.
    split : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : Environment s) (c : K) →
      P.Play (run src e c) ≃ Runs src e c
    split (Q.finish f) e c = idEquiv _
    split {s = s} (Q.followed f rest) e c = P.sequence-equiv k p ∙ₑ
      Σ-cong-equiv-snd (λ h → split rest (supply s e (P.value p h)) (P.end p h))
      where
      p = head f e c
      k : (x : K) → Paid → Resident x
      k x paid = run rest (supply s e paid) x

    observation : ∀ {c} (p : Resident c) → P.Play p → K × Paid
    observation p h = P.end p h , P.value p h

    observe : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : Environment s) (c : K) →
      Runs src e c → K × Paid
    observe (Q.finish f) e c = observation (head f e c)
    observe {s = s} (Q.followed f rest) e c (h , more) =
      observe rest (supply s e (P.value p h)) (P.end p h) more
      where p = head f e c

    private
      split-value : ∀ {c} (p : Resident c) (k : (x : K) → Paid → Resident x)
        (h : P.Play (P.bind p k)) →
        let first , later = P.split-play k p h in
        observation (P.bind p k) h ≡ observation (k (P.end p first) (P.value p first)) later
      split-value (P.ret v) k h = refl
      split-value (P.call o f) k (v , h) = split-value (f v) k h

    adequate : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : Environment s) (c : K)
      (h : P.Play (run src e c)) → observation (run src e c) h ≡ observe src e c (fst (split src e c) h)
    adequate (Q.finish f) e c h = refl
    adequate {s = s} (Q.followed f rest) e c h = split-value p k h ∙
      adequate rest (supply s e (P.value p first)) (P.end p first) later
      where
      p = head f e c
      k : (x : K) → Paid → Resident x
      k x paid = run rest (supply s e paid) x
      first = fst (P.split-play k p h)
      later = snd (P.split-play k p h)
