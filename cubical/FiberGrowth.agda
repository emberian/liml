{-# OPTIONS --cubical --safe --guardedness #-}
module FiberGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; Pushout→)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Empty.Properties using (isContrΠ⊥)
open import Cubical.Data.Bool using (Bool; false; true; not≢const)
open import ResidentProtocol using (Signature; module Protocol)
import TwoPort as Port
import CarryComposition as Carry

-- The old chart and the arriving chart can share a boundary in many ways.
-- In particular neither boundary map needs to be an embedding.
module Growth {o n b e : Level} {Old : Type o} {New : Type n} {Boundary : Type b}
              (left : Boundary → Old) (right : Boundary → New)
              (E : Pushout left right → Type e) where
  Fiber = Pushout left right
  Section = (x : Fiber) → E x
  Saved = (x : Old) → E (inl x)
  Added = (y : New) → E (inr y)

  restrict : Section → Saved
  restrict s x = s (inl x)

  Residual : Saved → Type (ℓ-max n (ℓ-max e b))
  Residual s = Σ[ fresh ∈ Added ] ((z : Boundary)
                → PathP (λ i → E (push z i)) (s (left z)) (fresh (right z)))

  extend : (s : Saved) → Residual s → Section
  extend s d (inl x) = s x
  extend s d (inr y) = d .fst y
  extend s d (push z i) = d .snd z i

  recover : (s : Section) → Residual (restrict s)
  recover s = (λ y → s (inr y)) , (λ z i → s (push z i))

  reconstruct : (s : Section) → extend (restrict s) (recover s) ≡ s
  reconstruct s = funExt λ { (inl x) → refl ; (inr y) → refl ; (push z i) → refl }

  descent : Section ≃ Σ Saved Residual
  descent = isoToEquiv (iso (λ s → restrict s , recover s)
                           (λ d → extend (fst d) (snd d)) (λ d → refl) reconstruct)

  -- Fix the actual old evidence, including its proof of agreement with a
  -- rebuilt section. The entire space of possible extensions is classified.
  growth-obligations : (s : Saved) → fiber restrict s ≃ Residual s
  growth-obligations s =
    Σ-cong-equiv-fst {B = λ d → fst d ≡ s} descent
    ∙ₑ invEquiv (fiberProjEquiv Saved Residual s)

  module Await (s : Saved) where
    data Cut : Type (ℓ-max n (ℓ-max b e)) where
      pending : Cut
      accepted : Residual s → Cut

    Request : Cut → Type₀
    Request pending = Unit
    Request (accepted _) = ⊥

    Response : (w : Cut) → Request w → Type (ℓ-max n (ℓ-max b e))
    Response pending tt = Residual s
    Response (accepted _) ()

    advance : (w : Cut) (o : Request w) → Response w o → Cut
    advance pending tt d = accepted d
    advance (accepted _) ()

    sig : Signature _ ℓ-zero _
    Signature.World sig = Cut
    Signature.Command sig = Request
    Signature.Answer sig = Response
    Signature.next sig = advance

    module VM = Protocol sig

    Result : Cut → Type (ℓ-max o (ℓ-max n (ℓ-max b e)))
    Result pending = Lift {j = ℓ-max o (ℓ-max n (ℓ-max b e))} ⊥
    Result (accepted d) = fiber restrict s

    resident : VM.Program Result pending
    resident = VM.call tt λ d → VM.ret (extend s d , refl)

    answer : (d : Residual s) → VM.Play resident
    answer d = d , tt*

    arrived : (d : Residual s) → VM.end resident (answer d) ≡ accepted d
    arrived d = refl

    reuse-old : (d : Residual s) (x : Old)
              → VM.value resident (answer d) .fst (inl x) ≡ s x
    reuse-old d x = refl

    use-new : (d : Residual s) (y : New)
            → VM.value resident (answer d) .fst (inr y) ≡ d .fst y
    use-new d y = refl

    use-seam : (d : Residual s) (z : Boundary)
             → (λ i → VM.value resident (answer d) .fst (push z i)) ≡ d .snd z
    use-seam d z = refl

-- A second growth may meet the first anywhere, including along an earlier
-- seam. The type of the second obligation depends on the section obtained
-- at the intervening cut. CarryComposition keeps the identifying path.
module TwoGrowths {o n b m c e : Level}
                  {Old : Type o} {New : Type n} {Boundary : Type b}
                  (left : Boundary → Old) (right : Boundary → New)
                  {More : Type m} {Rim : Type c}
                  (attach : Rim → Pushout left right) (outer : Rim → More)
                  (E : Pushout attach outer → Type e) where
  module First = Growth left right (λ x → E (inl x))
  module Second = Growth attach outer E

  staged-obligations : (s : First.Saved)
    → fiber (λ t → First.restrict (Second.restrict t)) s
    ≃ (Σ[ intermediate ∈ fiber First.restrict s ] Second.Residual (fst intermediate))
  staged-obligations s =
    Carry.carry-composition First.restrict Second.restrict s
    ∙ₑ Σ-cong-equiv-snd (λ intermediate → Second.growth-obligations (fst intermediate))

-- An actual change of charts may collapse cells. It consists of maps on
-- cases and boundary, and paths witnessing the two attaching squares.
-- Rebuilding a resident proof then restricting it gives the same section
-- as pulling back the residual reply and rebuilding in the new chart.
module Rechart {c e : Level} {O N B O' N' B' : Type c}
               (l : B → O) (r : B → N) (l' : B' → O') (r' : B' → N')
               (old : O → O') (fresh : N → N') (seam : B → B')
               (left-square : (λ z → old (l z)) ≡ (λ z → l' (seam z)))
               (right-square : (λ z → fresh (r z)) ≡ (λ z → r' (seam z)))
               (E : Pushout l' r' → Type e) where
  rechart : Pushout l r → Pushout l' r'
  rechart = Pushout→ l r l' r' seam old fresh left-square right-square

  module Target = Growth l' r' E
  module Source = Growth l r (λ x → E (rechart x))

  pull : (s : Target.Saved) → Target.Residual s → Source.Residual (λ x → s (old x))
  pull s d = Source.recover (λ x → Target.extend s d (rechart x))

  new-β : (s : Target.Saved) (d : Target.Residual s) (y : N)
        → pull s d .fst y ≡ d .fst (fresh y)
  new-β s d y = refl

  naturality : (s : Target.Saved) (d : Target.Residual s)
             → Source.extend (λ x → s (old x)) (pull s d) ≡ (λ x → Target.extend s d (rechart x))
  naturality s d = Source.reconstruct (λ x → Target.extend s d (rechart x))

  carry-reply : (s : Target.Saved) → Target.Await.VM.Play s (Target.Await.resident s)
              → Source.Await.VM.Play (λ x → s (old x)) (Source.Await.resident (λ x → s (old x)))
  carry-reply s (d , _) = Source.Await.answer (λ x → s (old x)) (pull s d)

  use-carried-reply : (s : Target.Saved) (ρ : Target.Await.VM.Play s (Target.Await.resident s))
    → Source.Await.VM.value (λ x → s (old x)) (Source.Await.resident (λ x → s (old x)))
        (carry-reply s ρ) .fst
    ≡ (λ x → Target.Await.VM.value s (Target.Await.resident s) ρ .fst (rechart x))
  use-carried-reply s (d , _) = naturality s d

-- For a disjoint arrival a new case is the entire request. It is possible
-- to attach an inhabited chart to an empty witness type; no default exists.
private
  fromEmpty : ∀ {a} {A : Type a} → ⊥ → A
  fromEmpty ()

module Disjoint {o n e : Level} {Old : Type o} {New : Type n}
                (E : Pushout {B = Old} {C = New} fromEmpty fromEmpty → Type e) where
  module G = Growth fromEmpty fromEmpty E

  new-cases-only : (s : G.Saved) → G.Residual s ≃ G.Added
  new-cases-only s = isoToEquiv (iso fst (λ fresh → fresh , fst isContrΠ⊥) (λ _ → refl)
    (λ { (fresh , onEmpty) i → fresh , snd isContrΠ⊥ onEmpty i }))

-- Both visible charts have a true and a false witness. The first seam
-- identifies the choices unchanged; over the second seam the clock swaps
-- them. No possible reply can consistently extend either saved choice.
module Twisted where
  pt : Bool → Unit
  pt _ = tt

  Options : Pushout pt pt → Type₀
  Options (inl _) = Bool
  Options (inr _) = Bool
  Options (push false i) = Bool
  Options (push true i) = Port.Address (Port.swap i)

  module G = Growth pt pt Options

  no-residual : (s : G.Saved) → G.Residual s → ⊥
  no-residual s (new , seam) = not≢const (s tt)
    (sym (Port.rename (s tt)) ∙ fromPathP {A = λ i → Port.Address (Port.swap i)} (seam true)
     ∙ sym (seam false))

  no-completed-receipt : (s : G.Saved) → G.Await.VM.Play s (G.Await.resident s) → ⊥
  no-completed-receipt s reply = no-residual s (fst reply)

  no-extension : (s : G.Saved) → fiber G.restrict s → ⊥
  no-extension s completion = no-residual s (G.growth-obligations s .fst completion)
