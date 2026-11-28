{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeCache where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice; substComposite)
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import InteractionDerivative as D

-- One incremental step chooses an actual delta, a path witnessing its
-- effect, and the cache that the next edit must receive.
Result : ∀ {a d b e c} {A : D.Edits a d} {B : D.Edits b e}
  (f : D.State A → D.State B) (K : D.State A → Type c)
  (x : D.State A) (u : D.Delta A x) → Type (ℓ-max b (ℓ-max e c))
Result {A = A} {B = B} f K x u =
  Σ[ v ∈ D.Delta B (f x) ] ((D.apply B (f x) v ≡ f (D.apply A x u)) × K (D.apply A x u))

record Machine {a d b e} (A : D.Edits a d) (B : D.Edits b e) (f : D.State A → D.State B)
  (c : Level) : Type (ℓ-max (ℓ-max a d) (ℓ-max (ℓ-max b e) (ℓ-suc c))) where
  field
    Cache : D.State A → Type c
    step : (x : D.State A) → Cache x → (u : D.Delta A x) → Result {A = A} {B = B} f Cache x u
open Machine public

fromView : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e} (F : D.View A B) →
  Machine A B (D.render F) ℓ-zero
Cache (fromView F) x = Unit*
step (fromView F) x k u = D.derive F x u , D.exact F x u , tt*

-- A seed gives a view for one edit from a fresh cache at any state.
withSeed : ∀ {a d b e c} {A : D.Edits a d} {B : D.Edits b e} {f : D.State A → D.State B}
  (M : Machine A B f c) → ((x : D.State A) → Cache M x) → D.View A B
D.render (withSeed {f = f} M seed) = f
D.derive (withSeed M seed) x u = fst (step M x (seed x) u)
D.exact (withSeed M seed) x u = fst (snd (step M x (seed x) u))

chain : ∀ {a d b e t w c c′} {A : D.Edits a d} {B : D.Edits b e} {C : D.Edits t w}
  {f : D.State A → D.State B} {g : D.State B → D.State C} →
  Machine A B f c → Machine B C g c′ → Machine A C (λ x → g (f x)) (ℓ-max c c′)
Cache (chain {f = f} M N) x = Cache M x × Cache N (f x)
step (chain {f = f} {g = g} M N) x (k , l) u =
  fst second , (fst (snd second) ∙ cong g p) , snd (snd first) , subst (Cache N) p (snd (snd second))
  where
  first = step M x k u
  p = fst (snd first)
  second = step N (f x) l (fst first)

onEdge : ∀ {a d b e c} {A : D.Edits a d} {B : D.Edits b e} {f : D.State A → D.State B}
  (M : Machine A B f c) {x y} → Cache M x → D.Edge A x y → D.Edge B (f x) (f y) × Cache M y
onEdge {f = f} M {x} k (u , p) =
  (fst result , fst (snd result) ∙ cong f p) , subst (Cache M) p (snd (snd result))
  where result = step M x k u

run : ∀ {a d b e c} {A : D.Edits a d} {B : D.Edits b e} {f : D.State A → D.State B}
  (M : Machine A B f c) {x y} → Cache M x → D.Trace A x y → D.Trace B (f x) (f y) × Cache M y
run M k D.done = D.done , k
run M k (D.step edge rest) =
  D.step (fst next) (fst suffix) , snd suffix
  where
  next = onEdge M k edge
  suffix = run M (snd next) rest

ordinary-trace : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e}
  (F : D.View A B) {x y} (k : Cache (fromView F) x) (t : D.Trace A x y) →
  fst (run (fromView F) k t) ≡ D.map-trace F t
ordinary-trace F k D.done = refl
ordinary-trace F k (D.step e es) =
  congS (D.step (D.on-edge F e)) (ordinary-trace F (snd (onEdge (fromView F) k e)) es)

-- A result includes the selected output delta and the particular path
-- witnessing its correctness. A cache map changes only the final cache.
mapResult : ∀ {a d b e c c′} {A : D.Edits a d} {B : D.Edits b e}
  {f : D.State A → D.State B} {K : D.State A → Type c} {L : D.State A → Type c′} →
  ((x : D.State A) → K x → L x) → ∀ {x u} →
  Result {A = A} {B = B} f K x u → Result {A = A} {B = B} f L x u
mapResult {A = A} pack {x} {u} (v , p , k) = v , p , pack (D.apply A x u) k

StepSquare : ∀ {a d b e c c′} {A : D.Edits a d} {B : D.Edits b e}
  {f : D.State A → D.State B} (M : Machine A B f c) (N : Machine A B f c′) →
  ((x : D.State A) → Cache M x → Cache N x) → Type _
StepSquare {A = A} {B = B} {f = f} M N pack = ∀ x k u →
  mapResult {A = A} {B = B} {f = f} {K = Cache M} {L = Cache N} pack {x} {u} (step M x k u)
    ≡ step N x (pack x k) u

module Compression {a d b e c c′} {A : D.Edits a d} {B : D.Edits b e}
  {f : D.State A → D.State B} (M : Machine A B f c)
  (Small : D.State A → Type c′) (pack : (x : D.State A) → Cache M x → Small x) where

  private
    packed : ∀ x → Cache M x → (u : D.Delta A x) → Result {A = A} {B = B} f Small x u
    packed x k u = mapResult {A = A} {B = B} {f = f} {K = Cache M} {L = Small}
      pack {x} {u} (step M x k u)

  SmallStep = (x : D.State A) → Small x → (u : D.Delta A x) → Result {A = A} {B = B} f Small x u

  compressed : SmallStep → Machine A B f c′
  Cache (compressed s) = Small
  step (compressed s) = s

  -- Entries with equal encodings must issue equal observed results,
  -- including their newly encoded caches and their correctness paths.
  Factors = ∀ x k l u → pack x k ≡ pack x l → packed x k u ≡ packed x l u

  necessary : (s : SmallStep) → StepSquare M (compressed s) pack → Factors
  necessary s sim x k l u p = sim x k u ∙ cong (λ h → s x h u) p ∙ sym (sim x l u)

  module Representatives (unpack : (x : D.State A) → Small x → Cache M x)
    (section : ∀ x h → pack x (unpack x h) ≡ h) where

    rebuild : SmallStep
    rebuild x h u = packed x (unpack x h) u

    sufficient : Factors → StepSquare M (compressed rebuild) pack
    sufficient eq x k u = eq x k (unpack x (pack x k)) u (sym (section x (pack x k)))

    determines : (s : SmallStep) → StepSquare M (compressed s) pack → rebuild ≡ s
    determines s sim i x h u =
      (sim x (unpack x h) u ∙ cong (λ h′ → s x h′ u) (section x h)) i

    lossless : (∀ x k → unpack x (pack x k) ≡ k) → StepSquare M (compressed rebuild) pack
    lossless retract x k u = cong (λ l → packed x l u) (sym (retract x k))

-- Running a suffix after the prefix uses the residual returned by the
-- prefix. This law compares the emitted trace and the terminal cache.
run-append : ∀ {a d b e c} {A : D.Edits a d} {B : D.Edits b e} {f : D.State A → D.State B}
  (M : Machine A B f c) {x y z} (k : Cache M x) (h : D.Trace A x y) (t : D.Trace A y z) →
  let prefix = run M k h
      suffix = run M (snd prefix) t
  in run M k (D.append h t) ≡ (D.append (fst prefix) (fst suffix) , snd suffix)
run-append M k D.done t = refl
run-append M k (D.step e rest) t =
  cong (λ r → D.step (fst next) (fst r) , snd r) (run-append M (snd next) rest t)
  where next = onEdge M k e

module Simulation {a d b e c c′} {A : D.Edits a d} {B : D.Edits b e}
  {f : D.State A → D.State B} (M : Machine A B f c) (N : Machine A B f c′)
  (pack : (x : D.State A) → Cache M x → Cache N x) (square : StepSquare M N pack) where

  -- Transport the compressed cache through the source edge path. The
  -- square compares the original output delta and its correctness path.
  on-edge : ∀ {x y} (k : Cache M x) (u : D.Edge A x y) →
    let a = onEdge M k u in (fst a , pack y (snd a)) ≡ onEdge N (pack x k) u
  on-edge {x} k (u , p) =
    congS (fst actual ,_) (sym (substCommSlice (Cache M) (Cache N) pack p (snd (snd result))))
    ∙ congS deliver (square x k u)
    where
    result = step M x k u
    actual = onEdge M k (u , p)
    deliver : Result {A = A} {B = B} f (Cache N) x u → _
    deliver (v , q , l) = (v , q ∙ cong f p) , subst (Cache N) p l

  on-trace : ∀ {x y} (k : Cache M x) (h : D.Trace A x y) →
    let a = run M k h in (fst a , pack y (snd a)) ≡ run N (pack x k) h
  on-trace k D.done = refl
  on-trace k (D.step edge rest) =
    congS (λ t → D.step (fst next) (fst t) , snd t) (on-trace (snd next) rest)
    ∙ congS (λ b → let t = run N (snd b) rest in D.step (fst b) (fst t) , snd t) (on-edge k edge)
    where next = onEdge M k edge

-- Feed the first stage's output into the second stage and retain both
-- final residuals in the order used by chain.
feed : ∀ {α β κ λ'} {X : Type α} {Y : Type β} {K : Type κ} {L : Type λ'} →
  X × K → (X → Y × L) → Y × (K × L)
feed (x , k′) next = fst (next x) , k′ , snd (next x)

module _ {a d b e c h k l} {A : D.Edits a d} {B : D.Edits b e} {C : D.Edits c h}
         {f : D.State A → D.State B} {g : D.State B → D.State C}
         (M : Machine A B f k) (N : Machine B C g l) where

  -- The first equality reassociates the delivered endpoint path; the
  -- second compares transport in the chained cache with both transports
  -- performed by independently running the stages.
  edge-chain : ∀ {x y} (k₀ : Cache M x) (l₀ : Cache N (f x)) (e : D.Edge A x y) →
    onEdge (chain M N) (k₀ , l₀) e ≡ feed (onEdge M k₀ e) (onEdge N l₀)
  edge-chain {x} k₀ l₀ (u , p) i =
    (w , route i) , subst (Cache M) p k′ , (sym (substComposite (Cache N) r (cong f p) l′) i)
    where
    v = fst (step M x k₀ u)
    r = fst (snd (step M x k₀ u))
    k′ = snd (snd (step M x k₀ u))
    n = step N (f x) l₀ v
    w = fst n
    q = fst (snd n)
    l′ = snd (snd n)
    route = sym (assoc q (cong g r) (cong g (cong f p))) ∙
      cong (q ∙_) (sym (cong-∙ g r (cong f p)))

  -- Feeding the entire trace forward yields the same individual deliveries
  -- and both final caches as running the composed machine.
  run-chain : ∀ {x y} (k₀ : Cache M x) (l₀ : Cache N (f x)) (t : D.Trace A x y) →
    run (chain M N) (k₀ , l₀) t ≡ feed (run M k₀ t) (run N l₀)
  run-chain k₀ l₀ D.done = refl
  run-chain k₀ l₀ (D.step e es) =
    congS (λ z → let tail = run (chain M N) (snd z) es in D.step (fst z) (fst tail) , snd tail)
      (edge-chain k₀ l₀ e) ∙
    congS (λ tail → D.step (fst n) (fst tail) , snd tail) (run-chain (snd m) (snd n) es)
    where
    m = onEdge M k₀ e
    n = onEdge N l₀ (fst m)

module StackMaximum where
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Nat.Properties using (max; znots)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.List.Base using (List; []; _∷_)

  data Edit : Type where
    push : ℕ → Edit
    pop  : Edit

  applyEdit : List ℕ → Edit → List ℕ
  applyEdit xs (push x) = x ∷ xs
  applyEdit [] pop = []
  applyEdit (x ∷ xs) pop = xs

  maximum : List ℕ → ℕ
  maximum [] = 0
  maximum (x ∷ xs) = max x (maximum xs)

  -- Each node certifies the maximum of the suffix starting there.
  Peak : List ℕ → Type
  Peak xs = Σ[ n ∈ ℕ ] n ≡ maximum xs

  Suffixes : List ℕ → Type
  Suffixes [] = Unit
  Suffixes (x ∷ xs) = Peak (x ∷ xs) × Suffixes xs

  current : (xs : List ℕ) → Suffixes xs → Peak xs
  current [] _ = 0 , refl
  current (x ∷ xs) c = fst c

  -- One comparison on push. Pop returns the existing tail cache.
  update : (xs : List ℕ) → Suffixes xs → (e : Edit) → Suffixes (applyEdit xs e)
  update xs c (push x) = (max x (fst old) , cong (max x) (snd old)) , c
    where old = current xs c
  update [] c pop = c
  update (x ∷ xs) c pop = snd c

  initialize : (xs : List ℕ) → Suffixes xs
  initialize [] = tt
  initialize (x ∷ xs) = update xs (initialize xs) (push x)

  stackEdits displayedEdits : D.Edits ℓ-zero ℓ-zero
  D.State stackEdits = List ℕ
  D.Delta stackEdits xs = Edit
  D.apply stackEdits = applyEdit
  D.State displayedEdits = ℕ
  D.Delta displayedEdits n = ℕ
  D.apply displayedEdits old replacement = replacement

  peakMachine : Machine stackEdits displayedEdits maximum ℓ-zero
  Machine.Cache peakMachine = Suffixes
  Machine.step peakMachine xs c e = fst peak , snd peak , next
    where
    next = update xs c e
    peak = current (applyEdit xs e) next

  -- Residuals feed the following calls. Saving 7 then 9 on a stack
  -- with maximum 4 emits 9 at the last push, 7 and 4 at the two pops.
  two-pops : (xs : List ℕ) (c : Suffixes xs) (a b : ℕ) →
    let c₁ = snd (snd (Machine.step peakMachine xs c (push a)))
        c₂ = snd (snd (Machine.step peakMachine (a ∷ xs) c₁ (push b)))
        c₃ = snd (snd (Machine.step peakMachine (b ∷ a ∷ xs) c₂ pop))
    in snd (snd (Machine.step peakMachine (a ∷ xs) c₃ pop)) ≡ c
  two-pops xs c a b = refl

  sample : List ℕ
  sample = fst pushed ∷ fst once ∷ fst twice ∷ []
    where
    xs = 4 ∷ 1 ∷ []
    seed = Machine.step peakMachine xs (initialize xs) (push 7)
    pushed = Machine.step peakMachine (7 ∷ xs) (snd (snd seed)) (push 9)
    once = Machine.step peakMachine (9 ∷ 7 ∷ xs) (snd (snd pushed)) pop
    twice = Machine.step peakMachine (7 ∷ xs) (snd (snd once)) pop

  sample-outputs : sample ≡ 9 ∷ 7 ∷ 4 ∷ []
  sample-outputs = refl

  -- No function of just the visible maximum can report the maximum
  -- after popping. Both inputs have the same top element as well.
  max-only-impossible : (next : ℕ → ℕ) →
    ((xs : List ℕ) → next (maximum xs) ≡ maximum (applyEdit xs pop)) → ⊥
  max-only-impossible next law =
    znots (sym (law (9 ∷ 0 ∷ [])) ∙ law (9 ∷ 1 ∷ []))

  -- Even knowing the maximum after one pop loses information needed
  -- after two pops. The residual stack of suffix maxima retains it.
  two-peaks-insufficient : (next : ℕ → ℕ → ℕ) →
    ((xs : List ℕ) → next (maximum xs) (maximum (applyEdit xs pop)) ≡
      maximum (applyEdit (applyEdit xs pop) pop)) → ⊥
  two-peaks-insufficient next law =
    znots (sym (law (9 ∷ 7 ∷ 0 ∷ [])) ∙ law (9 ∷ 7 ∷ 1 ∷ []))

  -- The runnable summary contains only suffix peaks. The commuting
  -- equation shows exactly which values survive erasure of certificates.
  erase : (xs : List ℕ) → Suffixes xs → List ℕ
  erase [] c = []
  erase (x ∷ xs) c = fst (fst c) ∷ erase xs (snd c)

  headPeak : List ℕ → ℕ
  headPeak [] = 0
  headPeak (x ∷ xs) = x

  rawStep : List ℕ → Edit → List ℕ
  rawStep ms (push x) = max x (headPeak ms) ∷ ms
  rawStep [] pop = []
  rawStep (m ∷ ms) pop = ms

  erase-step : (xs : List ℕ) (c : Suffixes xs) (e : Edit) →
    erase (applyEdit xs e) (update xs c e) ≡ rawStep (erase xs c) e
  erase-step [] c (push x) = refl
  erase-step (v ∷ vs) c (push x) = refl
  erase-step [] c pop = refl
  erase-step (v ∷ vs) c pop = refl

-- With a dependent downstream cache, even two identical emitted deltas
-- can cause different residual updates through their correctness paths.
module ClockResidual where
  import Cubical.HITs.S1.Base as S¹
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
  open import Cubical.Data.Empty.Base using (⊥)

  idle : Type → D.Edits ℓ-zero ℓ-zero
  D.State (idle X) = X
  D.Delta (idle X) _ = Unit
  D.apply (idle X) x _ = x

  first : S¹.ΩS¹ → Machine (idle Unit) (idle S¹.S¹) (λ _ → S¹.base) ℓ-zero
  Cache (first p) _ = Unit
  step (first p) _ _ _ = tt , p , tt

  counter : Machine (idle S¹.S¹) (idle Unit) (λ _ → tt) ℓ-zero
  Cache counter = S¹.helix
  step counter x z _ = tt , refl , z

  tick : ℤ → ℤ
  tick k = snd (snd (snd (step (chain (first (S¹.intLoop k)) counter) tt (tt , pos 0) tt)))

  reads : (k : ℤ) → tick k ≡ k
  reads = S¹.windingℤLoop

  different-residuals : tick (pos 0) ≡ tick (pos 1) → ⊥
  different-residuals p = 0≢1-ℤ (sym (reads (pos 0)) ∙ p ∙ reads (pos 1))
