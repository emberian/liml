{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsHigher where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
import ConversionSyntaxWords as Words
import ConversionSyntaxWordsHigherAddress as Addr
open Addr public using (Ref; relative; capture; address)

data Code {ℓ} (Op : Type ℓ) : Type ℓ where
  halt : Code Op
  invoke : Ref → Op → Code Op → Code Op
  test : Ref → ℕ → ℕ → Code Op → Code Op → Code Op

join : ∀ {ℓ} {Op : Type ℓ} → Code Op → Code Op → Code Op
join halt q = q
join (invoke r op p) q = invoke r op (join p q)
join (test r ix v yes no) q = test r ix v (join yes q) (join no q)

-- The depth advances only in a successful continuation. Both arms of a
-- guard begin at the depth that the guard actually tested.
link : ∀ {ℓ} {Op : Type ℓ} → ℕ → ℕ → Code Op → Words.Tree Op
link n m halt = Words.stop
link n m (invoke r op k) = Words.nextT (address n m r) op (link (suc n) m k)
link n m (test r ix v p q) = Words.caseT (address n m r) ix v (link n m p) (link n m q)

link-prog : ∀ {ℓ} {Op : Type ℓ} → ℕ → ℕ → Code Op → Words.Prog Op
link-prog n m halt = Words.skip
link-prog n m (invoke r op k) =
  Words.thenP (Words.perform (address n m r) op) (link-prog (suc n) m k)
link-prog n m (test r ix v p q) = Words.ifP (address n m r) ix v (link-prog n m p) (link-prog n m q)

compile-link : ∀ {ℓ} {Op : Type ℓ} (n m : ℕ) (p : Code Op) →
  Words.compile (link-prog n m p) ≡ link n m p
compile-link n m halt = refl
compile-link n m (invoke r op k) = cong (Words.nextT (address n m r) op) (compile-link (suc n) m k)
compile-link n m (test r ix v p q) = cong₂ (Words.caseT (address n m r) ix v) (compile-link n m p) (compile-link n m q)

module For {ℓ} (Frame Op Error : Type ℓ) (read : Frame → ℕ → Maybe ℕ) where
  module W = Words.For Frame Op Error read
  private module A = Addr.For Frame Op Error read
  open Words using (Phase)
  open W using (State; state; Entry; entry; Program; ok; no-cut; paused; refused)

  raw : Frame → List Frame → List Frame → List Entry → ℕ → State
  raw c hs pool = state (c ∷ (hs ++ pool))

  private
    inspect : Maybe Frame → ℕ → ℕ → Maybe Bool
    inspect nothing ix v = nothing
    inspect (just s) ix v = W.condition Words.now ix v (state (s ∷ []) [] zero)

    reads : (ph : Phase) (st : State) (ix v : ℕ) →
      W.condition ph ix v st ≡ inspect (W.at ph (W.history st)) ix v
    reads ph st ix v with W.at ph (W.history st)
    ... | nothing = refl
    ... | just s = refl

  -- Interpret an independently selected origin. The path witnesses why
  -- that origin can issue this exact physical command. Refusals return
  -- before any live/pool growth; their spent fuel is carried by W.next.
  private
    issue : (c : Frame) (hs pool : List Frame) (log : List Entry) (n : ℕ)
      (ph : Phase) (op : Op) (origin : Frame) → W.at ph (c ∷ (hs ++ pool)) ≡ just origin →
      ((origin new : Frame) → Program (raw new (c ∷ hs) pool (entry ph op origin new ∷ log) n)) →
      Program (raw c hs pool log (suc n))
    issue c hs pool log n ph op origin cert k = W.P.call (W.attempt ph op origin cert)
      (λ { (inl e) → W.P.ret (refused ph op e) ; (inr new) → k origin new })

  dispatch : (c : Frame) (hs pool : List Frame) (log : List Entry) (fuel : ℕ)
    (ph : Phase) (op : Op) (selected : Maybe Frame) →
    W.at ph (c ∷ (hs ++ pool)) ≡ selected →
    ((origin new : Frame) → Program (raw new (c ∷ hs) pool (entry ph op origin new ∷ log) (predℕ fuel))) →
    Program (raw c hs pool log fuel)
  dispatch c hs pool log fuel ph op selected same k with W.certify selected
  ... | nothing = W.P.ret (no-cut ph)
  ... | just (origin , chosen) with fuel
  ...   | zero = W.P.ret (paused ph op)
  ...   | suc n = issue c hs pool log n ph op origin (same ∙ chosen) k

  execute : Code Op → (c : Frame) (hs pool : List Frame) (log : List Entry) (fuel : ℕ) →
    Program (raw c hs pool log fuel)
  execute halt c hs pool log fuel = W.P.ret ok
  execute (invoke r op k) c hs pool log fuel = dispatch c hs pool log fuel ph op
    (A.at-ref (c ∷ hs) pool r) (A.address-lookup (c ∷ hs) pool r)
    (λ origin new → execute k new (c ∷ hs) pool (entry ph op origin new ∷ log) (predℕ fuel))
    where ph = address (suc (length hs)) (length pool) r
  execute (test r ix v p q) c hs pool log fuel = W.branch
    (inspect (A.at-ref (c ∷ hs) pool r) ix v) (address (suc (length hs)) (length pool) r)
    (execute p c hs pool log fuel) (execute q c hs pool log fuel)

  private
    packed-step : (c : Frame) (hs pool : List Frame) (log : List Entry) (fuel : ℕ) (ph : Phase) (op : Op)
      (k : (s : State) → Program s) →
      W.P.bind (W.L.normal (W.step ph op (raw c hs pool log fuel))) (W.proceed k) ≡
      dispatch c hs pool log fuel ph op (W.at ph (c ∷ (hs ++ pool))) refl (λ _ _ → k _)
    packed-step c hs pool log fuel ph op k with W.certify (W.at ph (c ∷ (hs ++ pool)))
    ... | nothing = refl
    ... | just (origin , chosen) with fuel
    ...   | zero = refl
    ...   | suc n = _∙_ {y = issue c hs pool log n ph op origin chosen (λ _ _ → k _)}
      (cong (W.P.call (W.attempt ph op origin chosen)) (funExt λ { (inl e) → refl ; (inr new) → refl }))
      (cong (λ eq → issue c hs pool log n ph op origin eq (λ _ _ → k _)) (lUnit chosen))

    step-at : (c : Frame) (hs pool : List Frame) (log : List Entry) (fuel : ℕ) (ph : Phase) (op : Op)
      (k : (s : State) → Program s) (o : Maybe Frame) (observed : W.at ph (c ∷ (hs ++ pool)) ≡ o) →
      W.P.bind (W.L.normal (W.step ph op (raw c hs pool log fuel))) (W.proceed k) ≡
      dispatch c hs pool log fuel ph op o observed (λ _ _ → k _)
    step-at c hs pool log fuel ph op k o = J
      (λ o same → W.P.bind (W.L.normal (W.step ph op (raw c hs pool log fuel))) (W.proceed k) ≡
                   dispatch c hs pool log fuel ph op o same (λ _ _ → k _))
      (packed-step c hs pool log fuel ph op k)

  -- Equality is at the open interaction-tree type, before a vat commits
  -- to any answer. The unlinked side consults the two lists separately.
  -- The physical side operates on their packed representation.
  compile-exact : (p : Code Op) (c : Frame) (hs pool : List Frame) (log : List Entry) (fuel : ℕ) →
    W.exec (link (suc (length hs)) (length pool) p) (raw c hs pool log fuel) ≡
    execute p c hs pool log fuel
  compile-exact halt c hs pool log fuel = refl
  compile-exact (invoke r op k) c hs pool log fuel =
    step-at c hs pool log fuel ph op (W.exec (link (suc depth) (length pool) k)) _ found ∙
    cong (dispatch c hs pool log fuel ph op _ found)
      (funExt λ origin → funExt λ new →
        compile-exact k new (c ∷ hs) pool (entry ph op origin new ∷ log) (predℕ fuel))
    where
    depth = suc (length hs)
    ph = address depth (length pool) r
    found = A.address-lookup (c ∷ hs) pool r
  compile-exact (test r ix v p q) c hs pool log fuel i =
    W.branch (condition-path i) ph (compile-exact p c hs pool log fuel i) (compile-exact q c hs pool log fuel i)
    where
    ph = address (suc (length hs)) (length pool) r
    condition-path = reads ph (raw c hs pool log fuel) ix v ∙
      cong (λ o → inspect o ix v) (A.address-lookup (c ∷ hs) pool r)
