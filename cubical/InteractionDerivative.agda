{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)

-- A delta is typed at the state to which it can be applied. It can
-- therefore retain a cursor, a source cut, or an authorization witness.
record Edits (s d : Level) : Type (ℓ-suc (ℓ-max s d)) where
  field
    State : Type s
    Delta : State → Type d
    apply : (x : State) → Delta x → State
open Edits public

record View {s d t e} (A : Edits s d) (B : Edits t e) : Type (ℓ-max (ℓ-max s d) (ℓ-max t e)) where
  field
    render : State A → State B
    derive : (x : State A) → Delta A x → Delta B (render x)
    exact : (x : State A) (u : Delta A x) →
      apply B (render x) (derive x u) ≡ render (apply A x u)
open View public

identity : ∀ {s d} (A : Edits s d) → View A A
render (identity A) x = x
derive (identity A) _ u = u
exact (identity A) _ _ = refl

infixl 35 _then_
_then_ : ∀ {a d b e c f} {A : Edits a d} {B : Edits b e} {C : Edits c f} → View A B → View B C → View A C
render (F then G) x = render G (render F x)
derive (F then G) x u = derive G (render F x) (derive F x u)
exact (F then G) x u = exact G (render F x) (derive F x u) ∙ cong (render G) (exact F x u)

-- A delivery to a specified next state keeps its concrete edit and the
-- proof identifying its result with that state. Equal endpoints need
-- not identify two deliveries; two occurrences may have distinct effects.
Edge : ∀ {s d} (A : Edits s d) → State A → State A → Type (ℓ-max s d)
Edge A x y = Σ[ u ∈ Delta A x ] apply A x u ≡ y

on-edge : ∀ {a d b e} {A : Edits a d} {B : Edits b e} (F : View A B) {x y} →
  Edge A x y → Edge B (render F x) (render F y)
on-edge F {x} (u , p) = derive F x u , exact F x u ∙ cong (render F) p

edge-identity : ∀ {a d} (A : Edits a d) {x y} (u : Edge A x y) → on-edge (identity A) u ≡ u
edge-identity A (u , p) = cong (u ,_) (sym (lUnit p))

edge-chain : ∀ {a d b e c f} {A : Edits a d} {B : Edits b e} {C : Edits c f}
  (F : View A B) (G : View B C) {x y} (edge : Edge A x y) →
  on-edge (F then G) edge ≡ on-edge G (on-edge F edge)
edge-chain F G {x} (u , p) = cong (derive G (render F x) (derive F x u) ,_)
  (sym (assoc q (cong (render G) r) (cong (render G) (cong (render F) p))) ∙
   cong (q ∙_) (sym (cong-∙ (render G) r (cong (render F) p))))
  where
    q = exact G (render F x) (derive F x u)
    r = exact F x u

chain-assoc : ∀ {a da b db c dc h dh} {A : Edits a da} {B : Edits b db}
  {C : Edits c dc} {H : Edits h dh} (F : View A B) (G : View B C) (K : View C H) →
  ((F then G) then K) ≡ (F then (G then K))
render (chain-assoc F G K i) x = render K (render G (render F x))
derive (chain-assoc F G K i) x u = derive K (render G (render F x)) (derive G (render F x) (derive F x u))
exact (chain-assoc F G K i) x u =
  (cong (k ∙_) (cong-∙ (render K) g (cong (render G) f))
    ∙ assoc k (cong (render K) g) (cong (render K) (cong (render G) f))) i
  where
    f = exact F x u
    g = exact G (render F x) (derive F x u)
    k = exact K (render G (render F x)) (derive G (render F x) (derive F x u))

chain-left-unit : ∀ {a d b e} {A : Edits a d} {B : Edits b e} (F : View A B) → (identity A then F) ≡ F
render (chain-left-unit F i) = render F
derive (chain-left-unit F i) = derive F
exact (chain-left-unit F i) x u = rUnit (exact F x u) (~ i)

chain-right-unit : ∀ {a d b e} {A : Edits a d} {B : Edits b e} (F : View A B) → (F then identity B) ≡ F
render (chain-right-unit F i) = render F
derive (chain-right-unit F i) = derive F
exact (chain-right-unit F i) x u = lUnit (exact F x u) (~ i)

-- A finite history can branch through different commands with the same
-- endpoint. Its individual cursor and delivery evidence is retained.
data Trace {s d} (A : Edits s d) : State A → State A → Type (ℓ-max s d) where
  done : ∀ {x} → Trace A x x
  step : ∀ {x y z} → Edge A x y → Trace A y z → Trace A x z

map-trace : ∀ {a d b e} {A : Edits a d} {B : Edits b e} (F : View A B) {x y} →
  Trace A x y → Trace B (render F x) (render F y)
map-trace F done = done
map-trace F (step u us) = step (on-edge F u) (map-trace F us)

trace-unit : ∀ {a d} {A : Edits a d} {x y} (h : Trace A x y) → map-trace (identity A) h ≡ h
trace-unit done = refl
trace-unit {A = A} {x = x} (step u us) = cong₂ step (edge-identity A {x = x} u) (trace-unit us)

trace-chain : ∀ {a d b e c f} {A : Edits a d} {B : Edits b e} {C : Edits c f}
  (F : View A B) (G : View B C) {x y} (h : Trace A x y) →
  map-trace (F then G) h ≡ map-trace G (map-trace F h)
trace-chain F G done = refl
trace-chain F G (step u us) = cong₂ step (edge-chain F G u) (trace-chain F G us)

append : ∀ {a d} {A : Edits a d} {x y z} → Trace A x y → Trace A y z → Trace A x z
append done t = t
append (step u us) t = step u (append us t)

map-append : ∀ {a d b e} {A : Edits a d} {B : Edits b e} (F : View A B) {x y z}
  (h : Trace A x y) (k : Trace A y z) →
  map-trace F (append h k) ≡ append (map-trace F h) (map-trace F k)
map-append F done k = refl
map-append F (step u us) k = cong (step (on-edge F u)) (map-append F us k)
