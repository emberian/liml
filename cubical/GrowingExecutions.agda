{-# OPTIONS --cubical --safe --guardedness #-}
module GrowingExecutions where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; invEq; equivΠCod; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isSetΠ; isPropΠ; isOfHLevelPathP'; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv; uaη)
open import Cubical.Functions.FunExtEquiv using (funExtDepEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ≡Prop)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.HITs.Pushout.Flattening using (module FlatteningLemma)
import ResidentProtocol as RP
import ResidentLanguage
import SourceEquations
import GrowingRequest
import FiberGrowth

-- Flatten the *executions* of a chart of callbacks. One attaching point
-- upstairs is a boundary point downstairs together with an entire old
-- execution. Its fresh endpoint is determined by the callback path.
module Runs {w c ans a o n b : Level} (S : RP.Signature w c ans)
            {A : RP.Signature.World S → Type a}
            {Old : Type o} {Fresh : Type n} {Rim : Type b}
            (left : Rim → Old) (right : Rim → Fresh)
            (branch : Pushout left right → Σ (RP.Signature.World S) (RP.Protocol.Program S A)) where
  module P = RP.Protocol S
  Reply = Pushout left right

  RunsAt : Reply → Type ans
  RunsAt z = P.Play (branch z .snd)

  Execution = Σ Reply RunsAt

  readback : Execution → Σ P.World A
  readback (z , run) = P.end (branch z .snd) run , P.value (branch z .snd) run

  play-seam : (s : Rim) → RunsAt (inl (left s)) ≡ RunsAt (inr (right s))
  play-seam s = cong RunsAt (push s)

  module Charts = FlatteningLemma left right (λ x → RunsAt (inl x))
                    (λ y → RunsAt (inr y)) (λ s → pathToEquiv (play-seam s))

  private
    chart-path : (z : Reply) → RunsAt z ≡ Charts.E z
    chart-path (inl _) = refl
    chart-path (inr _) = refl
    chart-path (push s i) j = uaη (play-seam s) (~ j) i

  -- The attaching maps upstairs retain the original receipt on the old
  -- side and transport it through the moving callback on the fresh side.
  classify-executions : Execution ≃ Pushout Charts.Σf Charts.Σg
  classify-executions = Σ-cong-equiv-snd (λ z → pathToEquiv (chart-path z)) ∙ₑ Charts.flatten

  old-chart : (x : Old) (ρ : RunsAt (inl x)) →
              classify-executions .fst (inl x , ρ) ≡ inl (x , ρ)
  old-chart x ρ i = inl (x , transportRefl ρ i)

  fresh-chart : (y : Fresh) (ρ : RunsAt (inr y)) →
                classify-executions .fst (inr y , ρ) ≡ inr (y , ρ)
  fresh-chart y ρ i = inr (y , transportRefl ρ i)

  -- Both the terminating cut and the dependent result travel with the run.
  readback-seam : (s : Rim) (ρ : RunsAt (inl (left s))) →
    readback (inl (left s) , ρ) ≡ readback (inr (right s) , transport (play-seam s) ρ)
  readback-seam s ρ i = readback (push s i , transport-filler (play-seam s) ρ i)

  -- Q can inspect the whole receipt, or factor through the pair returned by
  -- readback. The residual includes a witness for *every* moving receipt.
  module Policy {q : Level} (Q : Execution → Type q) where
    module D = FiberGrowth.Growth left right (λ z → (ρ : RunsAt z) → Q (z , ρ))

    Compatible : D.Saved → D.Added → Type (ℓ-max b (ℓ-max ans q))
    Compatible saved fresh = (s : Rim) {u : RunsAt (inl (left s))} {v : RunsAt (inr (right s))}
      (p : PathP (λ i → RunsAt (push s i)) u v) →
      PathP (λ i → Q (push s i , p i)) (saved (left s) u) (fresh (right s) v)

    classify-policies : (saved : D.Saved) →
      fiber D.restrict saved ≃ (Σ[ fresh ∈ D.Added ] Compatible saved fresh)
    classify-policies saved = D.growth-obligations saved ∙ₑ
      Σ-cong-equiv-snd (λ fresh → equivΠCod (λ s → invEquiv
        (funExtDepEquiv {A = λ i → RunsAt (push s i)} {B = λ i ρ → Q (push s i , ρ)}
                        {f = saved (left s)} {g = fresh (right s)})))

-- In the language, the moving callback above is exactly the repaired
-- program of the checked request, with its original clock and clause seams.
module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module R = L.Request

  module Grow {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
              (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G)
              {n b : Level} {Fresh : Type n} {Rim : Type b}
              (left : Rim → F (R.nameOf d g)) (right : Rim → Fresh) where
    module Repair = GrowingRequest.At.Grow X F gate d g left right
    module Repaired (o : Repair.Obligations) where
      open Runs signature {A = A} left right (Repair.grow-branches o) public

open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; Unit*; tt; tt*)
import TwoPort as Port

-- The old source makes two calls. Changing the second call's key changes
-- its receipt even though it always returns false at the same clock. Glue a
-- fresh chart to one old reply twice, once directly and once by swapping
-- this inner call's ports.
module SwappedCallback where
  Slots : Port.TwoPort → Type₁
  Slots x = Lift {j = ℓ-suc ℓ-zero} (Port.Address x)

  gate : Port.TwoPort → Port.TwoPort → Port.TwoPort
  gate _ _ = Port.standard

  open ResidentLanguage.Machine Port.TwoPort Slots gate
  module L = SourceEquations.Laws Port.TwoPort Slots gate

  Γ = extend empty name
  home : Σ (Unit* {ℓ-suc ℓ-zero}) (λ _ → Port.TwoPort) → Port.TwoPort
  home = snd
  key : Tm _ (λ _ → Port.TwoPort) home
  key = top
  request : L.Request {Γ = Γ} {x = home} {A = λ _ → Flag}
  request = L.request key falseT (inst key wk)
    (demand (inst key wk) falseT (inst (inst key wk) wk) (finish falseT))

  left : Bool → Slots Port.standard
  left _ = lift false
  right : Bool → Unit
  right _ = tt

  module G = At.Grow Port.TwoPort Slots gate request (tt* , Port.standard) left right
  open G.Repair using (Obligations; saved)
  repair : Obligations
  Obligations.next-cut repair _ = Port.standard
  Obligations.next-program repair _ = saved (lift false) .snd
  Obligations.clock-seam repair _ = refl
  Obligations.clause-seam repair false = refl
  Obligations.clause-seam repair true i =
    P.call (Port.swap i , lift false , (λ _ → Port.standard)) (λ _ → P.ret (lift false))

  module E = G.Repaired repair
  module Observe = E.Policy (λ _ → Bool)

  identical-returns : (e : E.Execution) → E.readback e ≡ (Port.standard , lift false)
  identical-returns (inl _ , ρ) = refl
  identical-returns (inr _ , ρ) = refl
  identical-returns (push false i , ρ) = refl
  identical-returns (push true i , ρ) = refl

  local-label : Observe.D.Saved
  local-label v ρ = lower (fst ρ)

  straight : PathP (λ i → E.RunsAt (push false i)) (lift false , tt*) (lift false , tt*)
  straight = refl

  swapped : PathP (λ i → E.RunsAt (push true i)) (lift true , tt*) (lift false , tt*)
  swapped i = lift (subst-filler Port.Address Port.swap true i) , tt*

  -- For any set of observable labels, two old executions with the same
  -- outer reply must receive the same label if the seams swap them. This
  -- single equality suffices: the other old outer reply stays unconstrained.
  module Labels {q : Level} (V : Type q) where
    module O = E.Policy (λ _ → V)
    module D = O.D

    module Fixed (old : D.Saved) where
      Same = old (lift false) (lift true , tt*) ≡ old (lift false) (lift false , tt*)

      necessary : fiber D.restrict old → Same
      necessary ext = agree true swapped ∙ sym (agree false straight)
        where agree = (O.classify-policies old .fst ext) .snd

      sufficient : Same → fiber D.restrict old
      sufficient eq = invEq (O.classify-policies old) ((λ _ _ → label) , compatible)
        where
        label = old (lift false) (lift false , tt*)
        pin : (ρ : E.RunsAt (inl (lift false))) → old (lift false) ρ ≡ label
        pin (lift false , tt*) = refl
        pin (lift true , tt*) = eq
        compatible : O.Compatible old (λ _ _ → label)
        compatible s {u} _ = pin u

      -- Stationary gluing already determines every fresh label. Set-valued
      -- observations have no further choices of equality witnesses.
      exact : isSet V → fiber D.restrict old ≃ Same
      exact setV = propBiimpl→Equiv
        (isOfHLevelRespectEquiv 1 (invEquiv (D.growth-obligations old)) unique)
        (setV _ _) necessary sufficient
        where
        unique : isProp (D.Residual old)
        unique (x , h) (y , k) = Σ≡Prop
          (λ fresh → isPropΠ (λ s → isOfHLevelPathP' 1 (isSetΠ (λ _ → setV)) _ _))
          (funExt (λ { tt → funExt (λ ρ → sym (λ i → h false i ρ) ∙ (λ i → k false i ρ)) }))

  label-cannot-survive : fiber Observe.D.restrict local-label → ⊥
  label-cannot-survive ext = true≢false (Labels.Fixed.necessary Bool local-label ext)
