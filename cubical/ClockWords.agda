{-# OPTIONS --cubical --safe --guardedness #-}
module ClockWords where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; true≢false)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List.Base using (List; _∷_; []; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
import PresentedImage
import TwoPort as Port

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module P = PresentedImage.At X F gate
  module In {G : Type ℓ} (Γ : P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    open P.Scope Γ x A

    -- A direction selects the first or second physical port pair. A Bool
    -- picks the currently occupied address in that pair.
    Address : Bool → Form → Type₀
    Address false z = Port.Address (fst (clocks z))
    Address true  z = Port.Address (snd (clocks z))

    observe : ∀ {a b} (p : node a ≡ node b) → Bool → Bool → Bool
    observe p false v = subst (Address false) p v
    observe p true v = subst (Address true) p v

    compose-observe : ∀ {a b c} (p : node a ≡ node b) (q : node b ≡ node c) (axis v : Bool) →
      observe (p ∙ q) axis v ≡ observe q axis (observe p axis v)
    compose-observe p q false = substComposite (Address false) p q
    compose-observe p q true = substComposite (Address true) p q

    inverse-observe : ∀ {a b} (p : node a ≡ node b) (axis v : Bool) →
      observe (sym p) axis (observe p axis v) ≡ v
    inverse-observe p false = subst⁻Subst (Address false) p
    inverse-observe p true = subst⁻Subst (Address true) p

    toggles : ∀ {a b} → Step a b → Bool → Bool
    toggles (β-true a b) axis = false
    toggles (β-false a b) axis = false
    toggles (left c s b) axis = not axis
    toggles (right c a t) axis = axis

    switch : Bool → Bool → Bool
    switch false v = v
    switch true v = not v

    invol : (change v : Bool) → switch change (switch change v) ≡ v
    invol false v = refl
    invol true v = notnot v

    single : ∀ {a b} (s : Step a b) (axis bit : Bool)
      → observe (edge s) axis bit ≡ switch (toggles s axis) bit
    single (β-true a b) false bit = refl
    single (β-true a b) true bit = refl
    single (β-false a b) false bit = refl
    single (β-false a b) true bit = refl
    single (left c s b) false bit = Port.rename bit
    single (left c s b) true bit = refl
    single (right c a t) false bit = refl
    single (right c a t) true bit = Port.rename bit

    backward : ∀ {a b} (s : Step a b) (axis bit : Bool)
      → observe (sym (edge s)) axis bit ≡ switch (toggles s axis) bit
    backward s axis bit =
      cong (observe (sym (edge s)) axis)
           (sym (single s axis (switch sw bit) ∙ invol sw bit))
      ∙ inverse-observe (edge s) axis (switch sw bit)
      where sw = toggles s axis

    data Word : Raw → Raw → Type (ℓ-suc ℓ) where
      done : ∀ {a} → Word a a
      forth : ∀ {a b c} → Step a b → Word b c → Word a c
      back : ∀ {a b c} → Step b a → Word b c → Word a c

    route : ∀ {a b} → Word a b → node a ≡ node b
    route done = refl
    route (forth s w) = edge s ∙ route w
    route (back s w) = sym (edge s) ∙ route w

    run : ∀ {a b} → Word a b → Bool → Bool → Bool
    run done axis bit = bit
    run (forth s w) axis bit = run w axis (switch (toggles s axis) bit)
    run (back s w) axis bit = run w axis (switch (toggles s axis) bit)

    run-correct : ∀ {a b} (w : Word a b) (axis bit : Bool)
      → observe (route w) axis bit ≡ run w axis bit
    run-correct done false bit = refl
    run-correct done true bit = refl
    run-correct (forth s w) axis bit = compose-observe (edge s) (route w) axis bit
      ∙ cong (observe (route w) axis) (single s axis bit)
      ∙ run-correct w axis (switch (toggles s axis) bit)
    run-correct (back s w) axis bit = compose-observe (sym (edge s)) (route w) axis bit
      ∙ cong (observe (route w) axis) (backward s axis bit)
      ∙ run-correct w axis (switch (toggles s axis) bit)

    switch-not : (s b : Bool) → switch s (not b) ≡ not (switch s b)
    switch-not false b = refl
    switch-not true b = refl

    flips : ∀ {a b} (w : Word a b) (axis initial : Bool) →
            run w axis (not initial) ≡ not (run w axis initial)
    flips done axis initial = refl
    flips (forth s w) axis initial = let t = toggles s axis in
      cong (run w axis) (switch-not t initial) ∙ flips w axis (switch t initial)
    flips (back s w) axis initial = let t = toggles s axis in
      cong (run w axis) (switch-not t initial) ∙ flips w axis (switch t initial)

    Code = Bool × Bool

    compile : ∀ {a b} → Word a b → Code
    compile w = run w false false , run w true false

    select : Code → Bool → Bool
    select (l , r) false = l
    select (l , r) true = r

    execute-code : Code → Bool → Bool → Bool
    execute-code code axis initial = switch initial (select code axis)

    select-compiled : ∀ {a b} (w : Word a b) (axis : Bool) → run w axis false ≡ select (compile w) axis
    select-compiled w false = refl
    select-compiled w true = refl

    compile-correct : ∀ {a b} (w : Word a b) (axis initial : Bool)
      → observe (route w) axis initial ≡ execute-code (compile w) axis initial
    compile-correct w axis false = run-correct w axis false ∙ select-compiled w axis
    compile-correct w axis true = run-correct w axis true ∙ flips w axis false ∙ cong not (select-compiled w axis)

    -- Equal higher conversions always compile to the same physical action.
    -- Other observers can retain more information than these two port pairs.
    path-invariant : ∀ {a b} (u v : Word a b) → route u ≡ route v → compile u ≡ compile v
    path-invariant u v h i = leg false i , leg true i
      where
      leg : (axis : Bool) → run u axis false ≡ run v axis false
      leg axis = sym (run-correct u axis false)
                 ∙ cong (λ p → observe p axis false) h ∙ run-correct v axis false

    -- The HOL/CakeML wire carries the complete word on one chosen axis.
    -- An idle occupies a position just as a swap does.
    trace : ∀ {a b} → Word a b → Bool → List Bool
    trace done axis = []
    trace (forth s w) axis = toggles s axis ∷ trace w axis
    trace (back s w) axis = toggles s axis ∷ trace w axis

    append : ∀ {a b c} → Word a b → Word b c → Word a c
    append done v = v
    append (forth s u) v = forth s (append u v)
    append (back s u) v = back s (append u v)

    trace-append : ∀ {a b c} (u : Word a b) (v : Word b c) (axis : Bool)
      → trace (append u v) axis ≡ trace u axis ++ trace v axis
    trace-append done v axis = refl
    trace-append (forth s u) v axis = cong (toggles s axis ∷_) (trace-append u v axis)
    trace-append (back s u) v axis = cong (toggles s axis ∷_) (trace-append u v axis)

    -- Equations of transportHolonomy.odd_swaps and requestTransport.rq_port,
    -- before the wire serializes the final Bool as 0 or 1.
    odd-swaps : List Bool → Bool
    odd-swaps [] = false
    odd-swaps (b ∷ bs) = switch b (odd-swaps bs)

    wire-port : Bool → List Bool → Bool
    wire-port initial word = switch initial (odd-swaps word)

    commute-run : ∀ {a b} (w : Word a b) (axis change : Bool)
      → run w axis (switch change false) ≡ switch change (run w axis false)
    commute-run w axis false = refl
    commute-run w axis true = flips w axis false

    parity : ∀ {a b} (w : Word a b) (axis : Bool)
      → run w axis false ≡ odd-swaps (trace w axis)
    parity done axis = refl
    parity (forth s w) axis = commute-run w axis (toggles s axis)
      ∙ cong (switch (toggles s axis)) (parity w axis)
    parity (back s w) axis = commute-run w axis (toggles s axis)
      ∙ cong (switch (toggles s axis)) (parity w axis)

    wire-port-correct : ∀ {a b} (w : Word a b) (axis initial : Bool)
      → observe (route w) axis initial ≡ wire-port initial (trace w axis)
    wire-port-correct w axis false = run-correct w axis false ∙ parity w axis
    wire-port-correct w axis true = run-correct w axis true ∙ flips w axis false
      ∙ cong not (parity w axis)

    -- An independent exchange preserves the clock action, yet a resident
    -- inspecting the serialized history can distinguish the two schedules.
    -- Thus exact logging refines the presented path semantics.
    module Exchange {g a a' b b'} (c : Guard g) (s : Step a a') (t : Step b b') where
      lr rl : Word (branch c a b) (branch c a' b')
      lr = forth (left c s b) (forth (right c a' t) done)
      rl = forth (right c a t) (forth (left c s b') done)

      same-route : route lr ≡ route rl
      same-route = cong (edge (left c s b) ∙_) (sym (rUnit (edge (right c a' t))))
        ∙ critical-routes c s t
        ∙ cong (edge (right c a t) ∙_) (rUnit (edge (left c s b')))

      same-action : compile lr ≡ compile rl
      same-action = path-invariant lr rl same-route

      different-histories : trace lr false ≡ trace rl false → ⊥
      different-histories eq = true≢false (cong first eq)
        where
        first : List Bool → Bool
        first [] = false
        first (b ∷ _) = b
