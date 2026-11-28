{-# OPTIONS --cubical --safe --guardedness #-}
module FiniteDonorVat where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; isEquiv; equivΠCod)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Cubical.Data.List.Base using (length; map)
open import Cubical.Data.List.Properties using (length-map)
import FiniteDonorFamily as Family

-- A vat owns a finite collection of independently typed slots. Its client
-- asks for each one and applies an installed, curried assembler to the replies.
module Vat {ℓ : Level} (n : ℕ) (D : Fin n → Type ℓ) (Target : Type ℓ)
           (pack : ((i : Fin n) → D i) ≃ Target) where
  data Key : Type ℓ where
    slot : Fin n → Key
    grant assembled : Key

  E : Key → Type ℓ
  E (slot i) = D i
  E grant = Lift {j = ℓ} Bool
  E assembled = Target

  module C = Family.Collect Key E (λ _ _ → grant)
  module M = C.M
  open M hiding (Run; returned)
  open C.Batch

  private
    -- The context contains one name per slot, the final cut, and one curried
    -- function. Its inhabitants need not contain any member of D i.
    Slots : ℕ → Type ℓ
    Slots zero = Unit*
    Slots (suc m) = Σ (Slots m) (λ _ → Key)

    slotsCon : (m : ℕ) → Con (Slots m)
    slotsCon zero = empty
    slotsCon (suc m) = extend (slotsCon m) name

    nameAt : ∀ {m} → Fin m → Slots m → Key
    nameAt fzero = snd
    nameAt (fsuc i) z = nameAt i (fst z)

    slotTerm : ∀ {m} (i : Fin m) → Tm (Slots m) (λ _ → Key) (nameAt i)
    slotTerm fzero = top
    slotTerm (fsuc i) = inst (slotTerm i) wk

    loadSlots : (m : ℕ) → (Fin m → Key) → Slots m
    loadSlots zero q = tt*
    loadSlots (suc m) q = loadSlots m (λ i → q (fsuc i)) , q fzero

    load-at : ∀ {m} (i : Fin m) (q : Fin m → Key) → nameAt i (loadSlots m q) ≡ q i
    load-at fzero q = refl
    load-at (fsuc i) q = load-at i (λ j → q (fsuc j))

    curriedTy : ∀ {G} (m : ℕ) (keys : Fin m → G → Key)
      (ts : (i : Fin m) → Tm G (λ _ → Key) (keys i)) (q : G → Key) →
      Tm G (λ _ → Key) q → Ty G (λ g → Family.Curried m (λ i → E (keys i g)) (E (q g)))
    curriedTy zero keys ts q t = evidence t
    curriedTy (suc m) keys ts q t =
      piT (evidence (ts fzero))
          (curriedTy m (λ i z → keys (fsuc i) (fst z)) (λ i → inst (ts (fsuc i)) wk)
                       (λ z → q (fst z)) (inst t wk))

    Names = Σ (Slots n) (λ _ → Key)
    namesCon : Con Names
    namesCon = extend (slotsCon n) name
    keyAt : Fin n → Names → Key
    keyAt i z = nameAt i (fst z)
    nameTerm : (i : Fin n) → Tm Names (λ _ → Key) (keyAt i)
    nameTerm i = inst (slotTerm i) wk
    Fold : Names → Type ℓ
    Fold z = Family.Curried n (λ i → E (keyAt i z)) (E (snd z))

  Frame = Σ Names Fold
  frameCon : Con Frame
  frameCon = extend namesCon (curriedTy n keyAt nameTerm snd top)

  batch : C.Batch n frameCon E
  current batch z = snd (fst z)
  currentTerm batch = inst top wk
  key batch i z = keyAt i (fst z)
  keyTerm batch i = inst (nameTerm i) wk
  warrant batch i z = lift true
  warrantTerm batch i = trueT
  consumer batch = snd
  consumerTerm batch = top

  private
    names : Names
    names = loadSlots n slot , assembled
    decodeSlots : ((i : Fin n) → E (keyAt i names)) ≃ ((i : Fin n) → D i)
    decodeSlots = equivΠCod (λ i → substEquiv E (load-at i slot))
    assemble : ((i : Fin n) → E (keyAt i names)) → Target
    assemble answers = pack .fst (decodeSlots .fst answers)

  frame : Frame
  frame = names , Family.curryFamily n assemble

  image : Image frameCon E
  image = C.familyImage batch (evidence top)

  Run = M.Run (body image) frame

  runs : Run ≃ ((i : Fin n) → D i)
  runs = C.complete-family batch frame ∙ₑ decodeSlots

  plays : P.Play (denote (body image) frame) ≃ ((i : Fin n) → D i)
  plays = C.complete-play batch frame ∙ₑ decodeSlots

  arrived : (r : Run) → stop (body image) frame r ≡ assembled
  arrived = C.stays batch frame

  returned : Run → Target
  returned r = subst E (arrived r) (result (body image) frame r)

  returned-pack : (r : Run) → returned r ≡ pack .fst (runs .fst r)
  returned-pack r = fromPathP (C.consumed batch frame r)
                    ∙ Family.curry-apply n assemble (C.recover batch frame r)

  services : Run ≃ Target
  services = returned , subst isEquiv (sym (funExt returned-pack)) ((runs ∙ₑ pack) .snd)

  -- The log mentions each installed slot once in enumeration order, with its
  -- own dependent reply. A zero-slot vat reaches the assembler without a call.
  transcript : (r : Run) → C.D.log (body image) frame r ≡
    map (λ i → slot i , runs .fst r i) (Family.slots n)
  transcript r = C.batch-log batch frame r ∙
    (λ t → map (λ i → slot-entry i t) (Family.slots n))
    where
    slot-entry : (i : Fin n) → Path (Σ Key E)
      (keyAt i names , C.recover batch frame r i) (slot i , runs .fst r i)
    slot-entry i j = load-at i slot j , toPathP {A = λ t → E (load-at i slot t)} {x = C.recover batch frame r i} refl j

  requests : Run → ℕ
  requests r = length (C.D.log (body image) frame r)

  request-count : (r : Run) → requests r ≡ n
  request-count r = cong length (transcript r)
    ∙ length-map (λ i → slot i , runs .fst r i) (Family.slots n) ∙ slot-count n
    where
    slot-count : (m : ℕ) → length (Family.slots m) ≡ m
    slot-count zero = refl
    slot-count (suc m) = cong suc (length-map fsuc (Family.slots m) ∙ slot-count m)
