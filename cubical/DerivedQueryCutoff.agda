{-# OPTIONS --cubical --safe --guardedness #-}
module DerivedQueryCutoff where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁; isPropPropTrunc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
import TwoPort as Port
import DependentQueryChain
import ResidentLanguage

-- Compare records in the destination fiber. The observer can refer to the
-- original transported record itself, including its evidence. Restriction to
-- truth-valued observers weakens exactly the information recoverable.
module Observers {ℓ} {T : Type ℓ} (old new : T) where
  All = (Q : T → Type ℓ) → Q old → Q new

  act : old ≡ new → All
  act p Q v = subst Q p v

  recover : All → old ≡ new
  recover run = run (old ≡_) refl

  Natural : All → Type _
  Natural run = (P Q : T → Type ℓ) (f : (z : T) → P z → Q z) (u : P old) →
    run Q (f old u) ≡ f new (run P u)

  natural-action : (p : old ≡ new) → Natural (act p)
  natural-action p P Q f u = substCommSlice P Q f p u

  recovered-action : (p : old ≡ new) → recover (act p) ≡ p
  recovered-action = J (λ y q → subst (old ≡_) q refl ≡ q) (substRefl {B = old ≡_} refl)

  normal : (run : All) → Natural run → (Q : T → Type ℓ) (v : Q old) →
    run Q v ≡ act (recover run) Q v
  normal run law Q v =
    cong (run Q) (sym (substRefl {B = Q} v)) ∙
    law (old ≡_) Q (λ z p → subst Q p v) refl

  Truth = (Q : T → Type ℓ) → ((z : T) → isProp (Q z)) → Q old → Q new

  preserve-truth : ∥ old ≡ new ∥₁ → Truth
  preserve-truth t Q prop a = Tr.rec (prop new) (λ p → subst Q p a) t

  requires-mere-path : Truth → ∥ old ≡ new ∥₁
  requires-mere-path run = run (λ z → ∥ old ≡ z ∥₁) (λ _ → isPropPropTrunc) ∣ refl ∣₁

module Source {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  open M

  module At {G : Type ℓ} {Γ : Con G} {x : G → X} {A B : X → Type ℓ}
    (supplier : Body Γ x A) (client : Following B supplier) (g : G)
    (Warrant : (x : X) → B x → Type ℓ) where

    Public = Σ X A
    Reached = Run supplier g
    report : Reached → Public
    report r = stop supplier g r , result supplier g r

    pending : (r : Reached) → P.Program B (fst (report r))
    pending r = residual supplier client g r

    -- A picked play can itself be a structured receipt. Warrant names
    -- precisely the retained evidence at its returned world and value.
    Saved : (z : Public) → P.Program B (fst z) → Type ℓ
    Saved _ k = Σ[ σ ∈ P.Play k ] Warrant (P.end k σ) (P.value k σ)

    Packet : Public → Type ℓ
    Packet z = Σ (P.Program B (fst z)) (Saved z)

    store : (r : Reached) → Saved (report r) (pending r) → Packet (report r)
    store r σ = pending r , σ

    -- r and s may be independently obtained private supplier runs.
    -- Keep the chosen comparison p; different loops of the public reply
    -- can act differently on a downstream packet.
    module ComparePackets {z w : Public} (p : z ≡ w) (a : Packet z) (b : Packet w) where

      Reuse = PathP (λ i → Packet (p i)) a b
      module O = Observers (subst Packet p a) b

      preserves : Reuse → O.All
      preserves h = O.act (fromPathP {A = λ i → Packet (p i)} h)

      necessary : O.All → Reuse
      necessary h = toPathP {A = λ i → Packet (p i)} (O.recover h)

      preserves-truth : ∥ Reuse ∥₁ → O.Truth
      preserves-truth t = O.preserve-truth (Tr.map (fromPathP {A = λ i → Packet (p i)}) t)

      necessary-for-truth : O.Truth → ∥ Reuse ∥₁
      necessary-for-truth h = Tr.map (toPathP {A = λ i → Packet (p i)}) (O.requires-mere-path h)

      Components =
        Σ[ k ∈ PathP (λ i → P.Program B (fst (p i))) (fst a) (fst b) ]
        Σ[ σ ∈ PathP (λ i → P.Play (k i)) (a .snd .fst) (b .snd .fst) ]
          PathP (λ i → Warrant (P.end (k i) (σ i)) (P.value (k i) (σ i))) (a .snd .snd) (b .snd .snd)

      components : Reuse ≃ Components
      components = isoToEquiv (iso (λ h → (λ i → h i .fst) , (λ i → h i .snd .fst) , (λ i → h i .snd .snd))
        (λ { (k , σ , e) i → k i , σ i , e i }) (λ _ → refl) (λ _ → refl))

    module Compare (r s : Reached) (p : report r ≡ report s)
      (a : Saved (report r) (pending r)) (b : Saved (report s) (pending s)) =
      ComparePackets p (store r a) (store s b)

    chain : {a b c : Public} {x : Packet a} {y : Packet b} {z : Packet c}
      (p : a ≡ b) (q : b ≡ c) → PathP (λ i → Packet (p i)) x y → PathP (λ i → Packet (q i)) y z →
      PathP (λ i → Packet ((p ∙ q) i)) x z
    chain p q = compPathP' {B = Packet} {p = p} {q = q}

    module Bind {D : X → Type ℓ} (k : (x : X) → B x → P.Program D x) where
      Next : (z : Public) → Packet z → Type ℓ
      Next z (c , σ , e) = P.Play (k (P.end c σ) (P.value c σ))

      joined : (z : Public) (a : Packet z) → Next z a →
        Σ[ c ∈ P.Program D (fst z) ] P.Play c
      joined z (c , σ , _) δ = P.bind c k , P.glue-play k c (σ , δ)

      -- An existing play of a further dependent query is transported with
      -- its inputs. The equation relates the entire bound interaction.
      retain : {z w : Public} {a : Packet z} {b : Packet w}
        (p : z ≡ w) (h : PathP (λ i → Packet (p i)) a b) (δ : Next z a) →
        Σ[ δ′ ∈ Next w b ] PathP (λ i → Σ[ c ∈ P.Program D (fst (p i)) ] P.Play c)
          (joined z a δ) (joined w b δ′)
      retain {z} {w} {a} {b} p h δ = subst Dep path δ ,
        (λ i → joined (p i) (h i) (subst-filler Dep path δ i))
        where
        Dep : Σ Public Packet → Type ℓ
        Dep (z , a) = Next z a
        path : Path (Σ Public Packet) (z , a) (w , b)
        path i = p i , h i

-- Both runs return at false with the public result false. The residual
-- still has its supplier's answer in scope. A different authored client
-- of this same supplier can choose to use only the published packet.
module Example where
  module Driver = DependentQueryChain.Driver Bool (λ _ → Bool)
  module M = Driver.M
  module C = Source Bool (λ _ → Bool) (λ x _ → x)
  b = Driver.resident zero
  env : Driver.Frame
  env = (((((tt* , false) , false) , true) , (λ q answer → answer)) , (λ _ _ → false , false))

  retain-answer : M.Following (λ _ → Bool) b
  retain-answer = M.finish M.top

  module Both = C.At b retain-answer env (λ _ _ → Unit*)
  yes no : Both.Reached
  yes = true , tt*
  no = false , tt*

  public-agreement : Both.report yes ≡ Both.report no
  public-agreement = refl

  module Cut = Both.Compare yes no public-agreement (tt* , tt*) (tt* , tt*)

  inspect : {z : Both.Public} → Both.Packet z → Bool
  inspect (k , δ , _) = M.P.value k δ

  separated : Cut.Reuse → ⊥
  separated h = true≢false (λ i → inspect {z = public-agreement i} (h i))

  impossible : Cut.O.All → ⊥
  impossible h = separated (Cut.necessary h)

  -- Re-reading the sealed result is also an authored lexical continuation.
  -- 'second packet' uses the original sealer stored in the closure.
  seal-again : M.Following (λ _ → Bool) b
  seal-again = M.finish (M.second {B = λ _ → Bool} packet)
    where
    seal = M.inst (M.top {A = λ _ → Driver.Seal}) M.wk
    key = M.inst (M.inst (M.inst M.top M.wk) M.wk) M.wk
    packet = M.app {B = λ _ → Driver.Packet} (M.app {B = λ _ → Bool → Driver.Packet} seal key) M.top

  module Value = C.At b seal-again env (λ _ _ → Unit*)
  module ValueCut = Value.Compare yes no refl (tt* , tt*) (tt* , tt*)

  rebuilt : ValueCut.Reuse
  rebuilt = refl

  -- Replace the supplier itself. The new public result takes two private
  -- queries. Its second key is computed from the answer to the first.
  longer = Driver.resident (suc zero)
  module Short = C.At b (M.finish M.falseT) env (λ _ _ → Unit*)
  module Long = C.At longer (M.finish M.falseT) env (λ _ _ → Unit*)
  one : Short.Reached
  one = true , tt*
  two : Long.Reached
  two = false , true , tt*

  -- The complete successor (code, selected play, evidence) survives.
  module ChangedSource = Short.ComparePackets {z = Short.report one} {w = Long.report two}
    refl (Short.store one (tt* , tt*)) (Long.store two (tt* , tt*))

  different-derivations : ChangedSource.Reuse
  different-derivations = refl

-- Here even the supplier run, its outward packet, and the archived
-- continuation are identical at the two ends. Reusing the same receipt
-- along the identity succeeds. Swapping the ports requires a new packet.
module Relabel where
  Read : Port.TwoPort → Type₁
  Read x = Lift {j = ℓ-suc ℓ-zero} (Port.Address x)
  module C = Source Port.TwoPort Read (λ x _ → x)
  module M = C.M
  Ctx = Σ (Unit* {ℓ-suc ℓ-zero} × Port.TwoPort) (λ z → Read (snd z))
  Γ : M.Con Ctx
  Γ = M.extend (M.extend M.empty M.name) (M.evidence M.top)
  cut : Ctx → Port.TwoPort
  cut a = snd (fst a)
  supplier : M.Body Γ cut (λ _ → M.Flag)
  supplier = M.finish M.falseT
  client : M.Following Read supplier
  client = M.finish M.top
  here : Ctx
  here = (tt* , Port.standard) , lift false
  module A = C.At supplier client here (λ _ _ → Unit*)
  stationary changed : A.report tt* ≡ A.report tt*
  stationary = refl
  changed i = Port.swap i , lift false
  module Along (p : A.report tt* ≡ A.report tt*) = A.Compare tt* tt* p (tt* , tt*) (tt* , tt*)

  unchanged : Along.Reuse stationary
  unchanged = refl

  offer : {z : Port.TwoPort} → M.P.Program Read z → Maybe (Port.Address z)
  offer (M.P.ret a) = just (lower a)
  offer (M.P.call _ _) = nothing

  rewired : PathP (λ i → Maybe (Port.Address (Port.swap i))) (just false) (just true)
  rewired i = just (subst-filler Port.Address Port.swap false i)

  needs-new-packet : Along.Reuse changed → ⊥
  needs-new-packet h = true≢false (just-inj true false
    (sym (fromPathP {A = λ i → Maybe (Port.Address (Port.swap i))} rewired) ∙
      fromPathP {A = λ i → Maybe (Port.Address (Port.swap i))} (λ i → offer (fst (h i)))))

  module Swapped = C.At supplier client ((tt* , Port.standard) , lift true) (λ _ _ → Unit*)

  reindexed : PathP (λ i → A.Packet (changed i)) (A.store tt* (tt* , tt*))
                (Swapped.store tt* (tt* , tt*))
  reindexed i = M.P.ret (lift (subst-filler Port.Address Port.swap false i)) , tt* , tt*
