{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedEvaluationObstruction where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit*; tt*; isContrUnit*)
import EffectFiniteUnbounded
import ReflectedRelationBase as Base
import ReflectedFreeTheorems
import ReflectedCommandRelations
import ReflectedJudgments
import ReflectedEcho
import ResidentProtocol as RP
import RelationalPlay

-- Separate the structural induction from the choice of ground bridge.
-- Every already supplied pair of replies has a contractible comparison;
-- the families of possible replies at the two cuts may still differ.
module Plays {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀)
             (D : RP.Signature w₁ c₁ r₁) where
  module O = RelationalPlay.Between S D
  module L = O.L
  module R = O.R
  module Compared {b} (B : O.Bridge b)
    (choices : ∀ {x y s c d} (o : O.Bridge.CommandR B {x} {y} s c d)
      (v : L.Answer x c) (u : R.Answer y d) → isContr (O.Bridge.AnswerR B o v u))
    {a₀ a₁ z} {A : L.World → Type a₀} {A′ : R.World → Type a₁}
    (Q : ∀ {x y} → O.Bridge.WorldR B x y → A x → A′ y → Type z) where
    module T = O.Lifted B Q
    module LC = EffectFiniteUnbounded.Lengths S A
    module RC = EffectFiniteUnbounded.Lengths D A′

    comparisons : ∀ {x y s p q} (d : T.ProgramR {x} {y} s p q)
      (ρ : L.Play p) (τ : R.Play q) → isContr (T.PlayR d ρ τ)
    comparisons (T.retR h) ρ τ = isContrUnit*
    comparisons (T.callR o k) (v , ρ) (u , τ) =
      isContrΣ (choices o v u) (λ t → comparisons (k v u t) ρ τ)

    request-count : ∀ {x y s p q} (d : T.ProgramR {x} {y} s p q)
      (ρ : L.Play p) (τ : R.Play q) → LC.count p ρ ≡ RC.count q τ
    request-count (T.retR h) ρ τ = refl
    request-count (T.callR o k) (v , ρ) (u , τ) =
      cong suc (request-count (k v u (fst (choices o v u))) ρ τ)

-- Opaque tickets can carry arbitrary proofs and have different inhabitants
-- at different cuts. The theorem compares two already completed plays.
module Observations {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
                    (G H : Base.Over.Ground Atom Edge m) where
  module F = ReflectedFreeTheorems.For Atom Edge
  module C = ReflectedCommandRelations.Interpret.For Atom Edge G H (F.indiscrete G H)
  module L = C.Left
  module R = C.Right
  open F.O.S

  module At {Γ : Con} (a : Ty (names Γ)) {γ δ} (e : C.Core.envR Γ γ δ) =
    Plays.Compared L.signature R.signature C.bridge (λ o v u → isContrUnit*)
      {A = λ x → L.El a (γ , x)} {A′ = λ y → R.El a (δ , y)}
      (λ {x} {y} → C.resultR a {γ} {δ} e {x} {y})

  module Boolean {Γ : Con} {γ δ} (e : C.Core.envR Γ γ δ) where
    module A = At (bool (names Γ)) {γ} {δ} e

    agree : ∀ {x} (c : Cmd Γ x (bool (names Γ)))
      (ρ : L.P.Play (L.execute c γ)) (τ : R.P.Play (R.execute c δ)) →
      (A.LC.count (L.execute c γ) ρ ≡ A.RC.count (R.execute c δ) τ) ×
      (lower (L.P.value (L.execute c γ) ρ) ≡ lower (R.P.value (R.execute c δ) τ))
    agree c ρ τ = A.request-count d ρ τ , Base.sameBit (lower (A.T.valueR {d = d} {ρ = ρ} {τ = τ}
                                                 (fst (A.comparisons d ρ τ))))
      where d = C.executeR c {γ} {δ} e

module Tower {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module T = ReflectedJudgments.Tower Atom Edge
  module L = T.L
  module U = T.Upper
  module M = T.U
  module O = Base.Over T.Judgment _≡_

  ground : O.Ground ℓ
  ground = record { World = T.Judgment ; Ticket = T.Read ; policy = λ x _ → x
                  ; point = λ j → j ; edge = λ _ _ e → e }

  -- In this interpretation every request can be answered constructively.
  -- It computes a length and bit even if the intended vat lacks a proof.
  unit-ground : O.Ground ℓ
  unit-ground = record { World = Unit* ; Ticket = λ _ → Unit* ; policy = λ _ _ → tt*
                       ; point = λ _ → tt* ; edge = λ _ _ _ → refl }
  module Erased = O.Sem unit-ground
  module Shape = Observations T.Judgment _≡_ unit-ground ground
  module UnitCost = EffectFiniteUnbounded.Lengths Erased.signature (λ _ → Lift {j = ℓ} Bool)

  answer-all : ∀ {a x} {A : Unit* {ℓ} → Type a} (p : Erased.P.Program A x) → Erased.P.Play p
  answer-all (Erased.P.ret _) = tt*
  answer-all (Erased.P.call o k) = tt* , answer-all (k tt*)

  boolean-terms = T.terms L.empty (L.bool L.empty)
  LowerTerm = T.Read boolean-terms
  Inputs = U.empty U.▻ T.quoted boolean-terms
  Result = U.bool (U.names Inputs)

  module Candidate {x : U.Key Inputs} (c : U.Cmd Inputs x Result) where
    run : (t : LowerTerm) → M.P.Program (λ _ → Lift {j = ℓ} Bool) (M.val-key x (tt* , t))
    run t = M.execute c (tt* , t)

    answer : (t : LowerTerm) → M.P.Play (run t) → Bool
    answer t ρ = lower (M.P.value (run t) ρ)

    module Cost = EffectFiniteUnbounded.Lengths M.signature (λ _ → Lift {j = ℓ} Bool)

    forecast : ℕ × Bool
    forecast = UnitCost.count p ρ , lower (Erased.P.value p ρ)
      where
      p = Erased.execute c (tt* , tt*)
      ρ = answer-all p

    exact : (t : LowerTerm) (ρ : M.P.Play (run t)) → forecast ≡ (Cost.count (run t) ρ , answer t ρ)
    exact t ρ i = fst h i , snd h i
      where
      h = Shape.Boolean.agree {Γ = Inputs} {γ = tt* , tt*} {δ = tt* , t}
              (tt* , tt*) c (answer-all (Erased.execute c (tt* , tt*))) ρ

    -- Applies even when the two externally supplied request traces differ.
    -- No trace, request key, ending cut or service ticket is identified here.
    uniform : (t v : LowerTerm) (ρ : M.P.Play (run t)) (τ : M.P.Play (run v)) →
      (Cost.count (run t) ρ ≡ Cost.count (run v) τ) × (answer t ρ ≡ answer v τ)
    uniform t v ρ τ = cong fst h , cong snd h
      where h = sym (exact t ρ) ∙ exact v τ

    -- Even existential correctness on just the two literals is impossible.
    -- A command may still fail to have a completed receipt at a given input.
    no-evaluator : ((b : Bool) → Σ[ ρ ∈ M.P.Play (run (L.bit b)) ] answer (L.bit b) ρ ≡ b) → ⊥
    no-evaluator realizes = false≢true
      (sym (snd (realizes false)) ∙ snd (uniform _ _ (fst (realizes false)) (fst (realizes true)))
                                  ∙ snd (realizes true))

  -- The comparison resident requests actual lower equality evidence. Its
  -- returned receipt retains the particular proof supplied by the service.
  module J = T.M
  Check : LowerTerm → Bool → Type ℓ
  Check t b = T.Read (T.conversion boolean-terms t (L.bit b))

  -- The candidate and the syntax under examination are part of the
  -- advertised statement. Each such statement generates a scoped upper
  -- command; its answer type varies with both endpoints in the lower syntax.
  module CheckAt (t : LowerTerm) (b : Bool) where
    from query : U.Key U.empty
    from = U.atom T.contexts
    query = U.atom (T.conversion boolean-terms t (L.bit b))
    Γ = U.empty U.▻ U.reply (U.gate from query)
    x = U.at from (U.drop {a = U.reply (U.gate from query)})
    q = U.at query (U.drop {a = U.reply (U.gate from query)})
    warrant : U.Tm Γ (U.reply (U.gate x q))
    warrant = subst (U.Tm Γ) (U.reply-pull (U.gate from query) U.drop
                            ∙ cong U.reply (U.gate-pull from query U.drop)) U.var
    module E = ReflectedEcho.Over.Resident T.Judgment _≡_ x q warrant
    module Live = E.At ground (tt* , L.empty)

    plays≃proofs : M.P.Play Live.program ≃ Check t b
    plays≃proofs = Live.output-equiv

    preserves-witness : (p : Check t b) → M.P.value Live.program (Live.run p) ≡ p
    preserves-witness p = Live.value-is-answer (Live.run p)

  check-body = J.body (T.archive 3)
  controls = T.install T.compare-terms

  receipt : (t : LowerTerm) (b : Bool) → Check t b → J.Run check-body controls
  receipt t b p = L.empty , L.bool L.empty , (t , L.bit b) , p , tt*

  checks-at : (t : LowerTerm) (b : Bool) (p : Check t b) →
    J.stop check-body controls (receipt t b p) ≡ T.conversion boolean-terms t (L.bit b)
  checks-at t b p = refl

  returns-proof : (t : LowerTerm) (b : Bool) (p : Check t b) →
    J.P.value (J.denote check-body controls) (J.encode check-body controls (receipt t b p)) ≡ p
  returns-proof t b p = refl

  module Checked {m} (g : Base.Over.Ground Atom Edge m) where
    module Lower = Base.Over.Sem Atom Edge g

    read : LowerTerm → Bool
    read t = lower (Lower.val t tt*)

    certified : (t : LowerTerm) (b : Bool) (p : Check t b) → read t ≡ b
    certified t b p = cong read (J.P.value (J.denote check-body controls)
                       (J.encode check-body controls (receipt t b p)))

    unique-bit : (t : LowerTerm) (b d : Bool) → Check t b → Check t d → b ≡ d
    unique-bit t b d p q = sym (certified t b p) ∙ certified t d q

    accepts : (t : LowerTerm) (b : Bool) → M.P.Play (CheckAt.Live.program t b) → read t ≡ b
    accepts t b ρ = cong read (CheckAt.plays≃proofs t b .fst ρ)

    incompatible : (t : LowerTerm) → M.P.Play (CheckAt.Live.program t false) →
                   M.P.Play (CheckAt.Live.program t true) → ⊥
    incompatible t ρ τ = false≢true (sym (accepts t false ρ) ∙ accepts t true τ)

    Reading : LowerTerm → Type ℓ
    Reading t = Σ[ b ∈ Bool ] M.P.Play (CheckAt.Live.program t b)

    -- A proof-carrying reader for every term would supply exactly Boolean
    -- canonicity for the lower syntax. The equivalence retains higher
    -- equalities between readings; uniqueness is used only for paths of bits.
    reading≃conversion : (t : LowerTerm) → Reading t ≃ Check t (read t)
    reading≃conversion t = Σ-cong-equiv-snd (CheckAt.plays≃proofs t) ∙ₑ
                           isoToEquiv (iso select (read t ,_) section retract)
      where
      select : (Σ[ b ∈ Bool ] Check t b) → Check t (read t)
      select (b , p) = subst (Check t) (sym (certified t b p)) p

      section : (p : Check t (read t)) → select (read t , p) ≡ p
      section p = cong (λ h → subst (Check t) h p) (isSetBool (read t) (read t) _ refl)
                  ∙ substRefl {B = Check t} p

      retract : (s : Σ[ b ∈ Bool ] Check t b) → (read t , select s) ≡ s
      retract (b , p) = sym (λ i → h i , subst-filler (Check t) h p i)
        where h = sym (certified t b p)

    total-reader≃canonicity :
      ((t : LowerTerm) → Reading t) ≃ ((t : LowerTerm) → t ≡ L.bit (read t))
    total-reader≃canonicity = equivΠCod reading≃conversion
