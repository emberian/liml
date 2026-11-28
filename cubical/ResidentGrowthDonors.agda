{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentGrowthDonors where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; equivFun; LiftEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.FinData.Base using (Fin)
import FiniteDonorVat
import ResidentLanguage
import SourceEquations
import ReflectedProgram
import ResidentGrowthRepair

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  private
    module M = ResidentLanguage.Machine X F gate using (Con; module P)
    module L = SourceEquations.Laws X F gate using (Request; module Request)
    module R = L.Request
    module Source = ReflectedProgram.Hosting X _≡_ X F gate (λ x → x) (λ _ _ p → p) using (Closure; meaning)

  Slots : ℕ → Type ℓ
  Slots n = Lift {j = ℓ} (Fin n)

  module Finite {G : Type ℓ} {Γ : M.Con G} {x : G → X} {A : X → Type ℓ}
    (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G)
    (fresh rim : ℕ) (left : Slots rim → F (R.nameOf d g)) (right : Slots rim → Slots fresh) where

    module H = ResidentGrowthRepair.At.Repair X F gate d g left right using
      (upper; Cuts; Clauses; Clocks; Seams; Repairs; Key; Read; cuts; clauses; clocks; seams; Run; runs;
       replay; returned; fill; module Growth)
    open H using (upper; Cuts; Clauses; Clocks; Seams; Repairs)

    -- A donor's address incorporates the completed earlier rounds. In
    -- particular a program seam request names the clock it must lie over.
    data Round : Type upper where
      cuts : Round
      clauses : (c : Cuts) → Round
      clocks : (c : Cuts) (k : Clauses c) → Round
      seams : (c : Cuts) (k : Clauses c) (h : Clocks c) → Round

    channel : Round → H.Key
    channel cuts = H.cuts
    channel (clauses c) = H.clauses c
    channel (clocks c k) = H.clocks c k
    channel (seams c k h) = H.seams c k h

    arity : Round → ℕ
    arity cuts = fresh
    arity (clauses c) = fresh
    arity (clocks c k) = rim
    arity (seams c k h) = rim

    Piece : (s : Round) → Fin (arity s) → Type upper
    Piece cuts i = Lift {j = upper} X
    Piece (clauses c) i = Source.Closure A (c (lift i))
    Piece (clocks c k) i = Lift {j = upper} (fst (H.Growth.saved (left (lift i))) ≡ c (right (lift i)))
    Piece (seams c k h) i = Lift {j = upper} (PathP (λ j → M.P.Program A (h (lift i) j))
      (snd (H.Growth.saved (left (lift i)))) (Source.meaning (k (right (lift i)))))

    pack : (s : Round) → ((i : Fin (arity s)) → Piece s i) ≃ H.Read (channel s)
    pack cuts = isoToEquiv (iso (λ f → lift (λ i → lower (f (lower i))))
                                 (λ c i → lift (lower c (lift i))) (λ _ → refl) (λ _ → refl))
    pack (clauses c) = isoToEquiv (iso (λ f i → f (lower i)) (λ k i → k (lift i))
                                       (λ _ → refl) (λ _ → refl))
    pack (clocks c k) = isoToEquiv (iso (λ f → lift (λ i → lower (f (lower i))))
        (λ h i → lift (lower h (lift i))) (λ _ → refl) (λ _ → refl))
    pack (seams c k h) = isoToEquiv (iso (λ f → lift (λ i → lower (f (lower i))))
        (λ t i → lift (lower t (lift i))) (λ _ → refl) (λ _ → refl))

    module Server (s : Round) =
      FiniteDonorVat.Vat (arity s) (Piece s) (H.Read (channel s)) (pack s) using (Run; services; frame; image; transcript; runs; plays; returned; requests; request-count)

    cutReplies : Server.Run cuts ≃ Cuts
    cutReplies = Server.services cuts ∙ₑ invEquiv LiftEquiv

    clauseReplies : (c : Cuts) → Server.Run (clauses c) ≃ Clauses c
    clauseReplies c = Server.services (clauses c)

    clockReplies : (c : Cuts) (k : Clauses c) → Server.Run (clocks c k) ≃ Clocks c
    clockReplies c k = Server.services (clocks c k) ∙ₑ invEquiv LiftEquiv

    seamReplies : (c : Cuts) (k : Clauses c) (h : Clocks c) → Server.Run (seams c k h) ≃ Seams c k h
    seamReplies c k h = Server.services (seams c k h) ∙ₑ invEquiv LiftEquiv

    -- The service result at one round determines the reply type of the next.
    -- A rim index may map to the same fresh case as another rim index. Each
    -- identification still requires its own dependent program path.
    RimRuns : (c : Cuts) (k : Clauses c) → Type upper
    RimRuns c k = Σ[ r ∈ Server.Run (clocks c k) ] Server.Run (seams c k (equivFun (clockReplies c k) r))

    ClauseRuns : Cuts → Type upper
    ClauseRuns c = Σ[ r ∈ Server.Run (clauses c) ] RimRuns c (equivFun (clauseReplies c) r)

    Runs : Type upper
    Runs = Σ[ r ∈ Server.Run cuts ] ClauseRuns (equivFun cutReplies r)

    rim-runs : (c : Cuts) (k : Clauses c) → RimRuns c k ≃ (Σ[ h ∈ Clocks c ] Seams c k h)
    rim-runs c k = Σ-cong-equiv (clockReplies c k) (λ r → seamReplies c k (equivFun (clockReplies c k) r))

    clause-runs : (c : Cuts) → ClauseRuns c ≃ (Σ[ k ∈ Clauses c ] Σ[ h ∈ Clocks c ] Seams c k h)
    clause-runs c = Σ-cong-equiv (clauseReplies c) (λ r → rim-runs c (equivFun (clauseReplies c) r))

    abstract
      repairs : Runs ≃ Repairs
      repairs = Σ-cong-equiv cutReplies (λ r → clause-runs (equivFun cutReplies r))

    -- Link the four callee images to the upper growth resident. Every finite
    -- interaction yields an actual run of its four guarded requests, and
    -- every such upper run has a contractible fiber of pointwise refinements.
    call : Runs → H.Run
    call rs = H.replay (equivFun repairs rs)

    refines : Runs ≃ H.Run
    refines = repairs ∙ₑ invEquiv H.runs

    private
      replayed-fill : (rep : Repairs) → H.returned (H.replay rep) ≡ H.fill rep
      replayed-fill (c , k , h , t) = refl

    returns : (rs : Runs) → H.returned (call rs) ≡ H.fill (equivFun repairs rs)
    returns rs = replayed-fill (equivFun repairs rs)

    refines-call : (rs : Runs) → equivFun refines rs ≡ call rs
    refines-call rs = refl
