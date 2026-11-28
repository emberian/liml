{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeNet where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; _or_)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Properties using (+-zero; +-assoc; +-comm)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import InteractionDerivativeCache as M
import InteractionDerivative as D
open D.Edits

module At (ℓ : Level) where
  Port = D.Edits ℓ ℓ
  Ctx = List Port

  -- A typed absence of an edit does not invoke the downstream gate.
  data Pulse (A : Port) (x : State A) : Type ℓ where
    quiet : Pulse A x
    fire : Delta A x → Pulse A x

  receive : (A : Port) (x : State A) → Pulse A x → State A
  receive A x quiet = x
  receive A x (fire u) = apply A x u

  Rows : Ctx → Type ℓ
  Rows [] = Unit*
  Rows (A ∷ Γ) = State A × Rows Γ

  Inputs : (Γ : Ctx) → Rows Γ → Type ℓ
  Inputs [] _ = Unit*
  Inputs (A ∷ Γ) (x , xs) = Pulse A x × Inputs Γ xs

  advance : (Γ : Ctx) (xs : Rows Γ) → Inputs Γ xs → Rows Γ
  advance [] _ _ = tt*
  advance (A ∷ Γ) (x , xs) (p , ps) = receive A x p , advance Γ xs ps

  dirty : (Γ : Ctx) {xs : Rows Γ} → Inputs Γ xs → Bool
  dirty [] _ = false
  dirty (_ ∷ Γ) (quiet , ps) = dirty Γ ps
  dirty (_ ∷ _) (fire _ , _) = true

  unaltered : (Γ : Ctx) (xs : Rows Γ) (ps : Inputs Γ xs) →
    dirty Γ ps ≡ false → advance Γ xs ps ≡ xs
  unaltered [] _ _ _ = refl
  unaltered (A ∷ Γ) (x , xs) (quiet , ps) h = cong (x ,_) (unaltered Γ xs ps h)
  unaltered (A ∷ Γ) _ (fire _ , _) h = Empty.rec (true≢false h)

  data Slot (A : Port) : Ctx → Type (ℓ-suc ℓ) where
    first : ∀ {Γ} → Slot A (A ∷ Γ)
    next : ∀ {Γ B} → Slot A Γ → Slot A (B ∷ Γ)

  get : ∀ {Γ A} → Slot A Γ → Rows Γ → State A
  get first xs = fst xs
  get (next k) xs = get k (snd xs)

  event : ∀ {Γ A} (k : Slot A Γ) (xs : Rows Γ) → Inputs Γ xs → Pulse A (get k xs)
  event first xs ps = fst ps
  event (next k) xs ps = event k (snd xs) (snd ps)

  slot-law : ∀ {Γ A} (k : Slot A Γ) (xs : Rows Γ) (ps : Inputs Γ xs) →
    receive A (get k xs) (event k xs ps) ≡ get k (advance Γ xs ps)
  slot-law first xs ps = refl
  slot-law (next k) xs ps = slot-law k (snd xs) (snd ps)

  -- Wiring can use a source zero, one or several times, and can join
  -- different types. Every slot references only earlier computed nodes.
  data Pins (Γ : Ctx) : Ctx → Type (ℓ-suc ℓ) where
    none : Pins Γ []
    take : ∀ {A Ξ} → Slot A Γ → Pins Γ Ξ → Pins Γ (A ∷ Ξ)

  sample : ∀ {Γ Ξ} → Pins Γ Ξ → Rows Γ → Rows Ξ
  sample none xs = tt*
  sample (take k ks) xs = get k xs , sample ks xs

  deliver : ∀ {Γ Ξ} (ks : Pins Γ Ξ) (xs : Rows Γ) → Inputs Γ xs → Inputs Ξ (sample ks xs)
  deliver none xs ps = tt*
  deliver (take k ks) xs ps = event k xs ps , deliver ks xs ps

  pins-law : ∀ {Γ Ξ} (ks : Pins Γ Ξ) (xs : Rows Γ) (ps : Inputs Γ xs) →
    advance Ξ (sample ks xs) (deliver ks xs ps) ≡ sample ks (advance Γ xs ps)
  pins-law none xs ps = refl
  pins-law (take k ks) xs ps = cong₂ _,_ (slot-law k xs ps) (pins-law ks xs ps)

  record Gate (Ξ : Ctx) (A : Port) : Type ℓ where
    field
      compute : Rows Ξ → State A
      update : (xs : Rows Ξ) → Inputs Ξ xs → Pulse A (compute xs)
      sound : (xs : Rows Ξ) (ps : Inputs Ξ xs) →
        receive A (compute xs) (update xs ps) ≡ compute (advance Ξ xs ps)
  open Gate public

  -- A gate which receives no pulse consults neither its update code
  -- nor its full evaluator. Its old output cell is already cached.
  record Reaction {A : Port} (old new : State A) : Type ℓ where
    constructor reacted
    field
      output : Pulse A old
      aligns : receive A old output ≡ new
      called : Bool
  open Reaction public

  private
    schedule : ∀ {Ξ A} (g : Gate Ξ A) (xs : Rows Ξ) (ps : Inputs Ξ xs) (h : Bool) →
      dirty Ξ ps ≡ h → Reaction {A} (compute g xs) (compute g (advance Ξ xs ps))
    schedule {Ξ} g xs ps false p = reacted quiet (cong (compute g) (sym (unaltered Ξ xs ps p))) false
    schedule g xs ps true _ = reacted (update g xs ps) (sound g xs ps) true

  apply-gate : ∀ {Ξ A} (g : Gate Ξ A) (xs : Rows Ξ) (ps : Inputs Ξ xs) →
    Reaction {A} (compute g xs) (compute g (advance Ξ xs ps))
  apply-gate {Ξ} g xs ps = schedule g xs ps (dirty Ξ ps) refl

  skips : ∀ {Ξ A} (g : Gate Ξ A) (xs : Rows Ξ) (ps : Inputs Ξ xs) → dirty Ξ ps ≡ false →
    let r = apply-gate g xs ps in (output r ≡ quiet) × (called r ≡ false)
  skips {Ξ} g xs ps h = decide (dirty Ξ ps) refl h
    where
      decide : (b : Bool) (w : dirty Ξ ps ≡ b) → b ≡ false →
        let r = schedule g xs ps b w in (output r ≡ quiet) × (called r ≡ false)
      decide false w p = refl , refl
      decide true w p = Empty.rec (true≢false p)

  data Net (Γ : Ctx) (Ω : Ctx) : Type (ℓ-suc ℓ) where
    outputs : Pins Γ Ω → Net Γ Ω
    let-node : ∀ {A Ξ} → Pins Γ Ξ → Gate Ξ A → Net (A ∷ Γ) Ω → Net Γ Ω

  render : ∀ {Γ Ω} → Net Γ Ω → Rows Γ → Rows Ω
  render (outputs ks) xs = sample ks xs
  render (let-node ks g rest) xs = render rest (compute g (sample ks xs) , xs)

  -- Cache values are the previously computed intermediate cells. The
  -- proof permits the cached representation to differ by an actual path.
  Cache : ∀ {Γ Ω} → Net Γ Ω → Rows Γ → Type ℓ
  Cache (outputs _) _ = Unit*
  Cache (let-node {A} ks g rest) xs =
    Σ[ y ∈ State A ] ((y ≡ compute g (sample ks xs)) × Cache rest (y , xs))

  seed : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) → Cache n xs
  seed (outputs _) xs = tt*
  seed (let-node ks g n) xs = compute g (sample ks xs) , refl , seed n (compute g (sample ks xs) , xs)

  read : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) → Cache n xs → Rows Ω
  read (outputs ks) xs _ = sample ks xs
  read (let-node ks g rest) xs (y , _ , cache) = read rest (y , xs) cache

  read-law : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (c : Cache n xs) → read n xs c ≡ render n xs
  read-law (outputs ks) xs c = refl
  read-law (let-node ks g rest) xs (y , h , c) =
    read-law rest (y , xs) c ∙ cong (λ v → render rest (v , xs)) h

  record Delivery {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (cache : Cache n xs) (ps : Inputs Γ xs) : Type ℓ where
    constructor batch
    field
      patches : Inputs Ω (read n xs cache)
      updated : Cache n (advance Γ xs ps)
      pasted : advance Ω (read n xs cache) patches ≡ read n (advance Γ xs ps) updated
      visits : List Bool
  open Delivery public

  private
    saved : ∀ {A : Port} {x y} (p : y ≡ x) → Pulse A x → Pulse A y
    saved _ quiet = quiet
    saved {A} p (fire u) = fire (subst (Delta A) (sym p) u)

    land : ∀ {A : Port} {x y} (p : y ≡ x) (u : Pulse A x) → receive A y (saved p u) ≡ receive A x u
    land p quiet = p
    land {A} p (fire u) i = apply A (p i) (transport-filler (λ j → Delta A (p (~ j))) u (~ i))

  run : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (cache : Cache n xs) (ps : Inputs Γ xs) → Delivery n xs cache ps
  run (outputs ks) xs c ps = batch (deliver ks xs ps) tt* (pins-law ks xs ps) []
  run (let-node {A} ks g rest) xs (y , h , c) ps =
    let q = apply-gate g (sample ks xs) (deliver ks xs ps)
        u = saved {A = A} h (output q)
        r = run rest (y , xs) c (u , ps)
        same = land {A = A} h (output q) ∙ aligns q ∙ cong (compute g) (pins-law ks xs ps)
    in batch (patches r) (receive A y u , same , updated r) (pasted r) (called q ∷ visits r)

  exact : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (cache : Cache n xs) (ps : Inputs Γ xs) →
    advance Ω (read n xs cache) (patches (run n xs cache ps)) ≡ render n (advance Γ xs ps)
  exact {Γ} n xs cache ps = pasted (run n xs cache ps) ∙ read-law n (advance Γ xs ps) (updated (run n xs cache ps))

  nodes : ∀ {Γ Ω} → Net Γ Ω → ℕ
  nodes (outputs _) = zero
  nodes (let-node _ _ rest) = suc (nodes rest)

  visit-once : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (cache : Cache n xs) (ps : Inputs Γ xs) →
    length (visits (run n xs cache ps)) ≡ nodes n
  visit-once (outputs _) _ _ _ = refl
  visit-once (let-node {A} ks g rest) xs (y , h , c) ps =
    cong suc (visit-once rest (y , xs) c
      (saved {A = A} h (output (apply-gate g (sample ks xs) (deliver ks xs ps))) , ps))

  idle : (Γ : Ctx) (xs : Rows Γ) → Inputs Γ xs
  idle [] xs = tt*
  idle (A ∷ Γ) (x , xs) = quiet , idle Γ xs

  private
    idle-flag : (Γ : Ctx) (xs : Rows Γ) → dirty Γ (idle Γ xs) ≡ false
    idle-flag [] xs = refl
    idle-flag (A ∷ Γ) (x , xs) = idle-flag Γ xs

    idle-event : ∀ {Γ A} (k : Slot A Γ) (xs : Rows Γ) → event k xs (idle Γ xs) ≡ quiet
    idle-event first xs = refl
    idle-event (next k) xs = idle-event k (snd xs)

    idle-pins : ∀ {Γ Ξ} (ks : Pins Γ Ξ) (xs : Rows Γ) → deliver ks xs (idle Γ xs) ≡ idle Ξ (sample ks xs)
    idle-pins none xs = refl
    idle-pins (take k ks) xs = cong₂ _,_ (idle-event k xs) (idle-pins ks xs)

  -- A quiescent turn leaves every output untouched and invokes zero
  -- gate derivatives, for any graph and any previously certified cache.
  skipped-nodes : ℕ → List Bool
  skipped-nodes zero = []
  skipped-nodes (suc n) = false ∷ skipped-nodes n

  quiescent : ∀ {Γ Ω} (n : Net Γ Ω) (xs : Rows Γ) (c : Cache n xs) →
    let out = run n xs c (idle Γ xs)
    in (patches out ≡ idle Ω (read n xs c)) × (visits out ≡ skipped-nodes (nodes n))
  quiescent (outputs ks) xs c = idle-pins ks xs , refl
  quiescent {Γ} (let-node {A} {Ξ} ks g rest) xs (y , h , c) =
    (cong (λ v → patches (run rest (y , xs) c v)) pulse ∙ fst unchanged) ,
      cong₂ _∷_ (snd skipped) (cong (λ v → visits (run rest (y , xs) c v)) pulse ∙ snd unchanged)
    where
      ins = deliver ks xs (idle Γ xs)
      skipped = skips g (sample ks xs) ins (cong (dirty Ξ) (idle-pins ks xs) ∙ idle-flag Ξ (sample ks xs))
      pulse = cong (λ u → saved {A = A} h u , idle Γ xs) (fst skipped)
      unchanged = quiescent rest (y , xs) c

  store : Ctx → Port
  State (store Γ) = Rows Γ
  Delta (store Γ) = Inputs Γ
  apply (store Γ) = advance Γ

  -- Expose the indicated DAG as a resident, so *this batch's* cache
  -- travels to the next reaction. The output path is part of its result.
  machine : ∀ {Γ Ω} (n : Net Γ Ω) → M.Machine (store Γ) (store Ω) (render n) ℓ
  M.Cache (machine n) = Cache n
  M.step (machine {Ω = Ω} n) xs cache ps =
    let packet = run n xs cache ps
        h = read-law n xs cache
        p = patches packet
        change = subst (Inputs Ω) h p
        arrived = λ i → advance Ω (h (~ i)) (transport-filler (λ j → Inputs Ω (h j)) p (~ i))
    in change , (arrived ∙ exact n xs cache ps) , updated packet

module Diamond where
  open At ℓ-zero

  counter : Port
  State counter = ℕ
  Delta counter _ = ℕ
  apply counter = _+_

  magnitude : ∀ {x} → Pulse counter x → ℕ
  magnitude quiet = 0
  magnitude (fire d) = d

  added : (x : ℕ) (p : Pulse counter x) → receive counter x p ≡ x + magnitude p
  added x quiet = sym (+-zero x)
  added x (fire _) = refl

  private
    exchange : ∀ x y p q → (x + y) + (p + q) ≡ (x + p) + (y + q)
    exchange x y p q = sym (+-assoc x y (p + q))
      ∙ cong (x +_) (+-assoc y p q ∙ cong (_+ q) (+-comm y p) ∙ sym (+-assoc p y q))
      ∙ +-assoc x p (y + q)

  plus : Gate (counter ∷ counter ∷ []) counter
  compute plus (x , y , _) = x + y
  update plus _ (p , q , _) = fire (magnitude p + magnitude q)
  sound plus (x , y , _) (p , q , _) =
    exchange x y (magnitude p) (magnitude q) ∙ cong₂ _+_ (sym (added x p)) (sym (added y q))

  offset : ℕ → Gate (counter ∷ []) counter
  compute (offset n) (x , _) = n + x
  update (offset n) _ (p , _) = fire (magnitude p)
  sound (offset n) (x , _) (p , _) = sym (+-assoc n x (magnitude p)) ∙ cong (n +_) (sym (added x p))

  -- Shared node s=x+x; branches 1+s and 2+s; one joining sum.
  -- The second source counter is deliberately outside the read set.
  Input = counter ∷ counter ∷ []
  Output = counter ∷ []
  graph : Net Input Output
  graph = let-node (take first (take first none)) plus
    (let-node (take first none) (offset 1)
      (let-node (take (next first) none) (offset 2)
        (let-node (take (next first) (take first none)) plus (outputs (take first none)))))

  model : Rows Input
  model = 3 , 700 , tt*
  cache = seed graph model

  original : read graph model cache ≡ (15 , tt*)
  original = refl

  active = run graph model cache (fire 2 , quiet , tt*)
  inactive = run graph model cache (quiet , fire 18 , tt*)

  update-shared : patches active ≡ (fire 8 , tt*)
  update-shared = refl
  final-row : advance Output (read graph model cache) (patches active) ≡ (23 , tt*)
  final-row = refl
  calls : visits active ≡ true ∷ true ∷ true ∷ true ∷ []
  calls = refl

  no-calls : visits inactive ≡ false ∷ false ∷ false ∷ false ∷ []
  no-calls = refl
  no-ui-patch : patches inactive ≡ (quiet , tt*)
  no-ui-patch = refl

-- Atomicity is observable. The equality lamp sees one common input row
-- for the paired increment. A caller deliberately splitting the same
-- inputs across two turns sees the transient unequal row.
module Lamp where
  open At ℓ-zero
  open Diamond using (counter; Input)
  open import Agda.Builtin.Nat using (_==_)

  lamp : Port
  State lamp = Bool
  Delta lamp _ = Bool
  apply lamp _ b = b

  choose : (x y : Bool) → Pulse lamp x
  choose false false = quiet
  choose true true = quiet
  choose false true = fire true
  choose true false = fire false

  choose-exact : (x y : Bool) → receive lamp x (choose x y) ≡ y
  choose-exact false false = refl
  choose-exact true true = refl
  choose-exact false true = refl
  choose-exact true false = refl

  equal : Gate Input lamp
  compute equal (x , y , _) = x == y
  update equal xs ps = choose (compute equal xs) (compute equal (advance Input xs ps))
  sound equal xs ps = choose-exact (compute equal xs) (compute equal (advance Input xs ps))

  graph : Net Input (lamp ∷ [])
  graph = let-node (take first (take (next first) none)) equal (outputs (take first none))
  model : Rows Input
  model = 0 , 0 , tt*
  old = seed graph model

  simultaneous = run graph model old (fire 1 , fire 1 , tt*)
  first-turn = run graph model old (fire 1 , quiet , tt*)
  second-turn = run graph (1 , 0 , tt*) (updated first-turn) (quiet , fire 1 , tt*)

  same-final-frame : patches simultaneous ≡ (quiet , tt*)
  same-final-frame = refl
  transient : patches first-turn ≡ (fire false , tt*)
  transient = refl
  restored : patches second-turn ≡ (fire true , tt*)
  restored = refl
