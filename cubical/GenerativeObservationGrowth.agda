{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv; uaη)
open import Cubical.Data.Bool using (Bool)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import Cubical.HITs.Pushout.Flattening as F
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationDispatch as Run
import FiberGrowth
import GrantHistoryCoverage

open import GenerativeObservationPermission using (Chart)
import GenerativeObservationPermission as Permits

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = Run.Model Addr K T Answers using (module W; module D; Paid; Installation; module Installed; value; read)

  module Vat (chart : K → Addr → M.Paid → Chart ℓ) where
    table = Permits.install Addr K T Answers chart
    module VM = M.Installed table using (module P; execute; branch; route; start)

    -- Each selected arm can be an entire resident which makes new ordinary
    -- demands and awaits further method grants at dependent destinations.
    module Branches (c : K) (a : Addr) (d : M.Paid)
        (yes no : VM.P.Program (λ _ → M.Paid) c) where
      open Chart (chart c a d)
      open VM.P using (Play; Program; value)

      resume : Grant → Program (λ _ → M.Paid) c
      resume g = VM.branch (choose g) yes no
      pending : Program (λ _ → M.Paid) c
      pending = VM.P.call (M.read a d) resume
      Tail : Grant → Type ℓ
      Tail g = Play (resume g)

      module Coverage = GrantHistoryCoverage.Tails left right Tail

      -- This equivalence computes the shape of all *complete runs*, with
      -- any later pending method calls still in the tail. A seam carries
      -- such a tail across the change of local permission presentation.
      module Flatten = F.FlatteningLemma left right
        (λ x → Tail (inl x)) (λ y → Tail (inr y))
        (λ s → pathToEquiv (cong Tail (push s)))

      private
        families : (g : Grant) → Tail g ≡ Flatten.E g
        families (inl x) = refl
        families (inr y) = refl
        families (push s i) j = uaη (cong Tail (push s)) (~ j) i

      complete-runs : Play pending ≃ Pushout Flatten.Σf Flatten.Σg
      complete-runs = pathToEquiv (λ j → Σ Grant (λ g → families g j)) ∙ₑ Flatten.flatten

      -- The result contains the destination and its particular paid
      -- reply. A specification may additionally inspect the entire
      -- interaction history that produced that result.
      module Post {e} (P : (run : Play pending) → M.Paid → Type e) where
        Q : (g : Grant) → Tail g → Type e
        Q g t = P (g , t) (value pending (g , t))

        module Safety = FiberGrowth.Growth left right (λ g → (t : Tail g) → Q g t)
        module Strategy = FiberGrowth.Growth left right (λ g → Σ (Tail g) (Q g))

        restrict : ((run : Play pending) → P run (value pending run)) → Safety.Saved
        restrict h x t = h (inl x , t)

        -- Exactly the missing proofs for ALL fresh plays, with agreement
        -- along each identified permission even when the tail type moves.
        survives : (old : Safety.Saved) → fiber restrict old ≃ Safety.Residual old
        survives old = flatten-curry ∙ₑ Safety.growth-obligations old
          where
          flatten-curry : fiber restrict old ≃ fiber Safety.restrict old
          flatten-curry = isoToEquiv (iso (λ { (h , p) → (λ g t → h (g , t)) , p })
            (λ { (h , p) → (λ { (g , t) → h g t }) , p }) (λ _ → refl) (λ _ → refl))

        -- A resident choosing a successful continuation needs one
        -- specific tail at each fresh grant, plus a receipt path on every seam.
        can-complete : (old : Strategy.Saved) →
          fiber Strategy.restrict old ≃ Strategy.Residual old
        can-complete = Strategy.growth-obligations

    module Read (c : K) (a : Addr) (d : M.Paid) (yes no : S.Instructions Addr M.Paid) where
      open Branches c a d (VM.execute yes c) (VM.execute no c) public

    -- Specialize the equivalence at an actual source instruction. A
    -- screenshot may reach this instruction after a physical reply has
    -- extended its scope with a new paid ticket.
    module AtSource {Γ} {s : G.Tel Γ} (c : K) (a : Addr) (subject : S.Operand s)
      (yes no : S.Route Addr s) (ρ : M.D.Env Γ) (η : M.W.WEnv s ρ) where
      module At = Read c a (M.value subject ρ η)
        (S.map-operands (λ p → M.value p ρ η) yes) (S.map-operands (λ p → M.value p ρ η) no)
        using (pending; complete-runs; module Post)
      source : VM.route (S.inspect a subject yes no) ρ η c ≡ At.pending
      source = refl
