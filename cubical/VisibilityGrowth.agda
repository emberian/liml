{-# OPTIONS --cubical --safe --guardedness #-}
module VisibilityGrowth where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_; equivΠCod; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isContrΠ; isOfHLevelPathP')
open import Cubical.Foundations.Univalence using (ua; pathToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtDepEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv; Σ-cong-equiv-snd; Σ-contractSnd)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import FiberGrowth
import GrowingRequest
import ResidentLanguage
import SourceEquations
import VisibleTotalSpace

-- A visible incidence is a reply together with a witness of visibility.
-- A viewport can therefore retain two observations of one reply through
-- different modes or histories. Evidence may depend on the witness itself.
module Slice {o n b v e : Level} {Old : Type o} {New : Type n} {Rim : Type b}
             (left : Rim → Old) (right : Rim → New)
             (View : Pushout left right → Type v)
             (E : (z : Pushout left right) → View z → Type e) where
  module G = FiberGrowth.Growth left right (λ z → (u : View z) → E z u)

  -- An obligation on an overlap is conditional on an identification
  -- of visible incidences across it. Both the membership and the output
  -- may change as the incidence crosses the overlap.
  Coherence : G.Saved → G.Added → Type _
  Coherence s fresh = (r : Rim) → {u : View (inl (left r))} {w : View (inr (right r))}
    → (cross : PathP (λ i → View (push r i)) u w)
    → PathP (λ i → E (push r i) (cross i)) (s (left r) u) (fresh (right r) w)

  Repairs : G.Saved → Type _
  Repairs s = Σ G.Added (Coherence s)

  pointwise : (s : G.Saved) → G.Residual s ≃ Repairs s
  pointwise s = Σ-cong-equiv-snd λ fresh → equivΠCod λ r →
    invEquiv (funExtDepEquiv {A = λ i → View (push r i)} {B = λ i → E (push r i)}
                             {f = s (left r)} {g = fresh (right r)})

  visible-extensions : (s : G.Saved) → fiber G.restrict s ≃ Repairs s
  visible-extensions s = G.growth-obligations s ∙ₑ pointwise s

  -- For a truth-valued assertion the overlaps need no supplied proof.
  -- Given its archived proof, survival is equivalent to proving the
  -- assertion at every visible incidence on the arriving chart.
  predicate-survival : ((z : G.Fiber) (u : View z) → isProp (E z u)) →
                       (s : G.Saved) → fiber G.restrict s ≃ G.Added
  predicate-survival prop s = G.growth-obligations s ∙ₑ
    Σ-contractSnd λ fresh → isContrΠ λ r →
      isOfHLevelPathP' {A = λ i → (u : View (push r i)) → E (push r i) u}
        0 (isPropΠ (prop (inr (right r)))) (s (left r)) (fresh (right r))

  Hit = λ (z : G.Fiber) → Σ (View z) (E z)
  OldHit = Σ Old (λ o → Hit (inl o))
  NewHit = Σ New (λ n → Hit (inr n))
  AnyHit = Σ G.Fiber Hit

  carry-hit : OldHit → AnyHit
  carry-hit (o , h) = inl o , h

  -- A *particular* old existential witness and its evidence survive
  -- by inclusion. For mere existence the two charts also exhaust all
  -- possibilities, even when a seam identifies their witnesses.
  hit-origins : ∥ AnyHit ∥₁ ≃ ∥ OldHit ⊎ NewHit ∥₁
  hit-origins = propBiimpl→Equiv squash₁ squash₁
      (PT.rec squash₁ (λ { (z , h) → locate z h })) (PT.map include-hit)
    where
    locate : (z : G.Fiber) → Hit z → ∥ OldHit ⊎ NewHit ∥₁
    locate (inl o) h = ∣ Sum.inl (o , h) ∣₁
    locate (inr n) h = ∣ Sum.inr (n , h) ∣₁
    locate (push r i) = isProp→PathP {B = λ j → Hit (push r j) → ∥ OldHit ⊎ NewHit ∥₁}
      (λ _ → isPropΠ (λ _ → squash₁))
      (λ h → ∣ Sum.inl (left r , h) ∣₁) (λ h → ∣ Sum.inr (right r , h) ∣₁) i
    include-hit : OldHit ⊎ NewHit → AnyHit
    include-hit (Sum.inl h) = carry-hit h
    include-hit (Sum.inr (n , h)) = inr n , h

-- A viewport change can introduce new reasons for displaying the same reply,
-- or identify a new reason with an archived one. The attachment describes
-- both. The reply itself may be anywhere, including on an earlier seam.
module Widen {z a b c e : Level} {Z : Type z} {V : Z → Type a} {More : Z → Type b}
             {Shared : Z → Type c}
             (archived : (x : Z) → Shared x → V x)
             (incoming : (x : Z) → Shared x → More x) where
  Wide : Z → Type _
  Wide x = Pushout (archived x) (incoming x)

  module Evidence (E : (x : Z) → Wide x → Type e) where
    module At (x : Z) = FiberGrowth.Growth (archived x) (incoming x) (E x)
    Narrow = (x : Z) → At.Saved x
    Expanded = (x : Z) → At.Section x

    clip : Expanded → Narrow
    clip section x = At.restrict x (section x)

    -- Fix the actual archived evidence, including its path of agreement.
    -- Distribute that path over replies before performing descent on views.
    widening-obligations : (s : Narrow) → fiber clip s ≃ ((x : Z) → At.Residual x (s x))
    widening-obligations s = isoToEquiv (iso separate assemble (λ _ → refl) (λ _ → refl))
      ∙ₑ equivΠCod (λ x → At.growth-obligations x (s x))
      where
      separate : fiber clip s → ((x : Z) → fiber (At.restrict x) (s x))
      separate (section , agreement) x = section x , (λ i → agreement i x)
      assemble : ((x : Z) → fiber (At.restrict x) (s x)) → fiber clip s
      assemble data′ = (λ x → data′ x .fst) , (λ i x → data′ x .snd i)

-- The two directions of change can intersect. Widening an already culled
-- screenshot on a grown reply space asks for new-view evidence even over
-- old replies, and for compatibility *of the widening repairs* at a reply
-- seam. If a view seam also occurs there, this last field contains a square.
module WidenGrowing {o n r a b c e : Level} {Old : Type o} {New : Type n} {Rim : Type r}
          (left : Rim → Old) (right : Rim → New)
          {V : Pushout left right → Type a} {More : Pushout left right → Type b}
          {Shared : Pushout left right → Type c}
          (archived : (z : Pushout left right) → Shared z → V z)
          (incoming : (z : Pushout left right) → Shared z → More z) where
  module W = Widen {e = e} archived incoming

  module On (E : (z : Pushout left right) → W.Wide z → Type e) where
    module Vw = W.Evidence E

    module Fix (s : Vw.Narrow) where
      module AlongReply = FiberGrowth.Growth left right (λ z → Vw.At.Residual z (s z))

      two-axis-obligations : fiber Vw.clip s ≃ Σ AlongReply.Saved AlongReply.Residual
      two-axis-obligations = Vw.widening-obligations s ∙ₑ AlongReply.descent

      -- Follow any shared observation along a reply seam. The view agreement
      -- itself varies: at each i this line in j joins archived to new evidence.
      intersection : (d : Σ AlongReply.Saved AlongReply.Residual) (r : Rim)
        {u : Shared (inl (left r))} {w : Shared (inr (right r))}
        (cross : PathP (λ i → Shared (push r i)) u w)
        → PathP (λ i → PathP (λ j → E (push r i) (push (cross i) j))
                              (s (push r i) (archived (push r i) (cross i)))
                              (d .snd .snd r i .fst (incoming (push r i) (cross i))))
                (d .fst (left r) .snd u) (d .snd .fst (right r) .snd w)
      intersection d r cross i j = d .snd .snd r i .snd (cross i) j

-- Use the actual open resident language both for the saved continuation
-- and for deciding what is visible. A receipt stores the viewport body's
-- run and a witness decoded from its result at the cut where that run ends.
module Source {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module R = L.Request

  module Request {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
          (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G)
          {n b : Level} {New : Type n} {Rim : Type b}
          (left : Rim → F (R.nameOf d g)) (right : Rim → New) where
    module Growing = GrowingRequest.At.Grow X F gate d g left right
    Replies = Pushout left right

    module Camera {D : Type ℓ} {Δ : Con D} {at : D → X} {Code : X → Type ℓ}
           (camera : Body Δ at Code) (environment : Replies → D)
           {v : Level} (sees : (x : X) → Code x → Type v) where
      Seen : Replies → Type _
      Seen z = Σ[ ρ ∈ Run camera (environment z) ]
                 sees (stop camera (environment z) ρ) (result camera (environment z) ρ)

      module Screen = Slice left right Seen (λ _ _ → Growing.Branch)

      saved : Screen.G.Saved
      saved old _ = Growing.saved old

      -- A completion may choose a clock and continuation per actual visible
      -- mode. In particular, an unseen new reply contributes no branch.
      viewport-repairs : fiber Screen.G.restrict saved ≃ Screen.Repairs saved
      viewport-repairs = Screen.visible-extensions saved

      module Minimal = VisibleTotalSpace.Field.Repair left right Seen (λ _ _ → Growing.Branch)

      -- One overlap obligation per archived visible incidence suffices,
      -- even when the resident has several receipts for the same reply.
      minimal-viewport-repairs : fiber Screen.G.restrict saved ≃ Σ Screen.G.Added (Minimal.VisibleSeams saved)
      minimal-viewport-repairs = Minimal.exact saved

      interpreted : (z : Replies) → P.Program Code (at (environment z))
      interpreted z = denote camera (environment z)
      Played : Replies → Type _
      Played z = Σ[ ρ ∈ P.Play (interpreted z) ]
                   sees (P.end (interpreted z) ρ) (P.value (interpreted z) ρ)

      -- The source run may compute a different cut for every reply. Both
      -- that cut and its returned code move in the visibility equivalence.
      visibility-adequacy : (z : Replies) → Seen z ≃ Played z
      visibility-adequacy z = Σ-cong-equiv (run-adequacy camera (environment z)) λ ρ →
        pathToEquiv (λ i → sees (stop-adequacy camera (environment z) ρ i)
                                (result-adequacy camera (environment z) ρ i))

      module VM = Slice left right Played (λ _ _ → Growing.Branch)

      interpreted-repairs : Screen.Repairs saved ≃ VM.Repairs (λ old _ → Growing.saved old)
      interpreted-repairs = pathToEquiv (λ i →
        Slice.Repairs left right (λ z → ua (visibility-adequacy z) i)
          (λ _ _ → Growing.Branch) (λ old _ → Growing.saved old))
