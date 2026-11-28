{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentGrowthRepair where

open import Cubical.Foundations.Prelude hiding (Sub; empty; fill)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_; equivCtrPath)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv; Σ-contractFst; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import ResidentLanguage
import ReflectedProgram
import GrowingRequest
import GrowingExecutions
import DependentQueryChain

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  module W = GrowingRequest.At X F gate
  module L = W.L
  module R = W.R
  module Source = ReflectedProgram.Hosting X _≡_ X F gate (λ x → x) (λ _ _ p → p)

  module Repair {G : Type ℓ} {Γ : M.Con G} {x : G → X} {A : X → Type ℓ}
    (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G)
    {Fresh Rim : Type ℓ} (left : Rim → F (R.nameOf d g)) (right : Rim → Fresh) where

    module Growth = W.Grow d g left right
    module O = Growth.Obligations
    module Gluing = Growth.Gluing
    upper = ℓ-suc ℓ

    Cuts = Fresh → X
    Clauses : Cuts → Type upper
    Clauses c = (v : Fresh) → Source.Closure A (c v)
    Clocks : Cuts → Type ℓ
    Clocks c = (s : Rim) → fst (Growth.saved (left s)) ≡ c (right s)
    Seams : (c : Cuts) → Clauses c → Clocks c → Type ℓ
    Seams c k h = (s : Rim) → PathP (λ i → M.P.Program A (h s i))
      (snd (Growth.saved (left s))) (Source.meaning (k (right s)))
    Repairs = Σ[ c ∈ Cuts ] Σ[ k ∈ Clauses c ] Σ[ h ∈ Clocks c ] Seams c k h
    Filled = fiber Gluing.restrict Growth.saved

    obligations : Repairs → Growth.Obligations
    O.next-cut (obligations (c , k , h , t)) = c
    O.next-program (obligations (c , k , h , t)) v = Source.meaning (k v)
    O.clock-seam (obligations (c , k , h , t)) = h
    O.clause-seam (obligations (c , k , h , t)) = t

    fill : Repairs → Filled
    fill r = Growth.grow-branches (obligations r) , refl

    -- Each channel records the actual prefix of the dialogue. After a donor
    -- sends a clock path, the clause path must lie over precisely that path.
    data Key : Type upper where
      boot cuts : Key
      clauses : Cuts → Key
      clocks : (c : Cuts) → Clauses c → Key
      seams : (c : Cuts) (k : Clauses c) → Clocks c → Key
      repaired : Key

    Read : Key → Type upper
    Read boot = Unit*
    Read cuts = Lift {j = upper} Cuts
    Read (clauses c) = Clauses c
    Read (clocks c k) = Lift {j = upper} (Clocks c)
    Read (seams c k h) = Lift {j = upper} (Seams c k h)
    Read repaired = Lift {j = upper} Filled

    module D = DependentQueryChain.Driver Key Read
    module U = D.M

    next : D.Next
    next boot _ = cuts
    next cuts c = clauses (lower c)
    next (clauses c) k = clocks c k
    next (clocks c k) h = seams c k (lower h)
    next (seams c k h) _ = repaired
    next repaired _ = repaired

    seal : D.Seal
    seal (seams c k h) t = repaired , lift (fill (c , k , h , lower t))
    seal q v = q , v

    frame : D.Frame
    frame = (((((tt* , boot) , tt*) , cuts) , next) , seal)
    image = D.image 3
    resident = U.body image
    Run = U.Run resident frame

    record-answers : Run → Repairs
    record-answers (lift c , k , lift h , lift t , tt*) = c , k , h , t
    replay : Repairs → Run
    replay (c , k , h , t) = lift c , k , lift h , lift t , tt*
    runs : Run ≃ Repairs
    runs = isoToEquiv (iso record-answers replay (λ _ → refl) (λ _ → refl))
    plays : U.P.Play (U.denote resident frame) ≃ Repairs
    plays = invEquiv (U.run-adequacy resident frame) ∙ₑ runs

    arrived : (r : Run) → U.stop resident frame r ≡ repaired
    arrived (c , k , h , t , tt*) = refl
    returned : Run → Filled
    returned (c , k , h , t , u) = lower (U.result resident frame (c , k , h , t , u))
    returned-fill : (r : Run) → returned r ≡ fill (record-answers r)
    returned-fill (c , k , h , t , tt*) = refl

    -- Executing the selected branch uses the old lower program or the donor's
    -- generated command. On the rim these computations are joined by the two
    -- supplied paths, so a play may be reindexed along the actual chosen seam.
    branch : Run → Gluing.Section
    branch r = fst (returned r)
    old : (r : Run) (v : F (R.nameOf d g)) → branch r (inl v) ≡ Growth.saved v
    old (c , k , h , t , tt*) v = refl
    fresh : (r : Run) (v : Fresh) → branch r (inr v) ≡
      (fst (record-answers r) v , Source.meaning (fst (snd (record-answers r)) v))
    fresh (c , k , h , t , tt*) v = refl
    boundary : (rep : Repairs) (s : Rim) →
      Path (Growth.saved (left s) ≡ (O.next-cut (obligations rep) (right s) ,
                                     O.next-program (obligations rep) (right s)))
      (λ i → branch (replay rep) (push s i))
      (λ i → O.clock-seam (obligations rep) s i , O.clause-seam (obligations rep) s i)
    boundary (c , k , h , t) s = refl

    module Executions (r : Run) where
      open GrowingExecutions.Runs M.signature {A = A} left right (branch r) public

    -- Characterize which semantic repairs admit *source* donors. Two
    -- different closures denoting the same callback may both realize one
    -- repair. A higher equality between denotations remains part of the data.
    Programs : Cuts → Type ℓ
    Programs c = (v : Fresh) → M.P.Program A (c v)
    evaluate : ∀ {c} → Clauses c → Programs c
    evaluate k v = Source.meaning (k v)
    Realizes : Growth.Obligations → Type upper
    Realizes o = Σ[ k ∈ Clauses (O.next-cut o) ] evaluate k ≡ O.next-program o

    private
      Attach : (c : Cuts) → Programs c → Type ℓ
      Attach c f = Σ[ h ∈ Clocks c ] ((s : Rim) → PathP
        (λ i → M.P.Program A (h s i)) (snd (Growth.saved (left s))) (f (right s)))
      Expanded = Σ[ c ∈ Cuts ] Σ[ k ∈ Clauses c ]
                 Σ[ z ∈ singl (evaluate k) ] Attach c (fst z)

      expand : Repairs ≃ Expanded
      expand = Σ-cong-equiv-snd λ c → Σ-cong-equiv-snd λ k →
        invEquiv (Σ-contractFst {B = λ z → Attach c (fst z)} (isContrSingl (evaluate k)))

      pack : Expanded → Σ Growth.Obligations Realizes
      O.next-cut (fst (pack (c , k , (f , p) , h , t))) = c
      O.next-program (fst (pack (c , k , (f , p) , h , t))) = f
      O.clock-seam (fst (pack (c , k , (f , p) , h , t))) = h
      O.clause-seam (fst (pack (c , k , (f , p) , h , t))) = t
      snd (pack (c , k , (f , p) , h , t)) = k , p
      unpack : Σ Growth.Obligations Realizes → Expanded
      unpack (o , k , p) = O.next-cut o , k , (O.next-program o , p) , O.clock-seam o , O.clause-seam o

    source-obligations : Repairs ≃ Σ Growth.Obligations Realizes
    source-obligations = expand ∙ₑ isoToEquiv (iso pack unpack (λ _ → refl) (λ _ → refl))

    implementable : Run ≃ (Σ[ z ∈ Filled ] Realizes (Growth.exact .fst z))
    implementable = runs ∙ₑ source-obligations ∙ₑ invEquiv (Σ-cong-equiv-fst {B = Realizes} Growth.exact)

    exposed-fill : (r : Repairs) → Growth.exact .fst (fill r) ≡ obligations r
    exposed-fill r i = Growth.expose (substRefl {B = Gluing.Residual} {x = Growth.saved} (Growth.glue (obligations r)) i)

    classified-result : (r : Run) → fst (implementable .fst r) ≡ returned r
    classified-result (lift c , k , lift h , lift t , tt*) =
      cong fst (equivCtrPath Growth.exact (obligations rep) (fill rep , exposed-fill rep))
      where rep = c , k , h , t

    -- Fix the exact section *and* its restriction receipt. A donor history
    -- yielding that target is precisely a source realization of its residual.
    target-runs : (z : Filled) → fiber returned z ≃ Realizes (Growth.exact .fst z)
    target-runs z =
      Σ-cong-equiv-snd (λ r → pathToEquiv (cong (λ v → v ≡ z) (sym (classified-result r)))) ∙ₑ
      Σ-cong-equiv-fst {B = λ a → fst a ≡ z} implementable ∙ₑ
      invEquiv (fiberProjEquiv Filled (λ a → Realizes (Growth.exact .fst a)) z)
