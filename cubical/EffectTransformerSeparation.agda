{-# OPTIONS --cubical --safe --guardedness #-}
module EffectTransformerSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List using (List; []; _∷_; _++_; rev; rev-rev; ++-unit-r)
import ResidentProtocol as RP
import ResidentHandler as RH
import EffectShape
import EffectTransformersPrograms as E

-- Requests name externally visible events on a journal with a single cut.
-- Each is acknowledged exactly once, so a complete history is a word.
journal : RP.Signature ℓ-zero ℓ-zero ℓ-zero
journal = record { World = Unit ; Command = λ _ → Bool
                 ; Answer = λ _ _ → Unit ; next = λ _ _ _ → tt }
module J = EffectShape.For journal
module P = J.P
module Class = E.Clock journal journal Unit (λ x → x) (λ x → x) tt tt

word : ∀ {a} {A : Unit → Type a} → P.Program A tt → List Bool
word (P.ret z) = []
word (P.call o k) = o ∷ word (k tt)

output : ∀ {a} {A : Unit → Type a} → P.Program A tt → A tt
output (P.ret z) = z
output (P.call o k) = output (k tt)

emit : ∀ {a} {A : Unit → Type a} → List Bool → A tt → P.Program A tt
emit [] z = P.ret z
emit (o ∷ ops) z = P.call o (λ _ → emit ops z)

word-emit : ∀ {a} {A : Unit → Type a} (ops : List Bool) (z : A tt) →
            word (emit {A = A} ops z) ≡ ops
word-emit [] z = refl
word-emit {A = A} (o ∷ ops) z = cong (o ∷_) (word-emit {A = A} ops z)

output-emit : ∀ {a} {A : Unit → Type a} (ops : List Bool) (z : A tt) →
              output (emit {A = A} ops z) ≡ z
output-emit [] z = refl
output-emit {A = A} (o ∷ ops) z = output-emit {A = A} ops z

word-complete : ∀ {a} {A : Unit → Type a} (p : P.Program A tt) → emit (word p) (output p) ≡ p
word-complete (P.ret z) = refl
word-complete (P.call o k) i = P.call o (λ _ → word-complete (k tt) i)

-- A whole-image edit can reconstruct any request order while remaining
-- parametric in what the last event returns.
reverse : ∀ {a} (A : Unit → Type a) → Class.Input A → Class.Output A
reverse A p = emit (rev (word p)) (output p)

involutive : ∀ {a} (A : Unit → Type a) (p : Class.Input A) → reverse A (reverse A p) ≡ p
involutive A p = cong₂ (emit {A = A})
  (cong rev (word-emit {A = A} (rev (word p)) (output p)) ∙ rev-rev (word p))
  (output-emit {A = A} (rev (word p)) (output p)) ∙ word-complete p

private
  word-bind : ∀ {a b} {A : Unit → Type a} {B : Unit → Type b} (p : P.Program A tt)
              (k : (w : Unit) → A w → P.Program B w)
            → word (P.bind p k) ≡ word p ++ word (k tt (output p))
  word-bind (P.ret z) k = refl
  word-bind (P.call o t) k = cong (o ∷_) (word-bind (t tt) k)

  map-word : ∀ {a b} {A : Unit → Type a} {B : Unit → Type b}
             (f : (w : Unit) → A w → B w) (p : P.Program A tt) → word (J.mapP f p) ≡ word p
  map-word f p = word-bind p (λ w z → P.ret (f w z)) ∙ ++-unit-r (word p)

  map-out : ∀ {a b} {A : Unit → Type a} {B : Unit → Type b}
             (f : (w : Unit) → A w → B w) (p : P.Program A tt) → output (J.mapP f p) ≡ f tt (output p)
  map-out f (P.ret a) = refl
  map-out f (P.call o k) = map-out f (k tt)

  map-emit : ∀ {a b} {A : Unit → Type a} {B : Unit → Type b}
             (f : (w : Unit) → A w → B w) (ops : List Bool) (z : A tt)
           → J.mapP f (emit {A = A} ops z) ≡ emit {A = B} ops (f tt z)
  map-emit f [] z = refl
  map-emit f (o ∷ ops) z i = P.call o (λ _ → map-emit f ops z i)

natural : ∀ {h} → Class.Probe.Natural h reverse
natural A B f p = map-emit f (rev (word p)) (output p)
  ∙ sym (cong₂ (emit {A = B}) (cong rev (map-word f p)) (map-out f p))

-- All target effects produced while servicing a source prefix have already
-- been emitted when the open source continuation finally arrives.
module Online {e} (H : RH.Between.Handler journal journal e) where
  module I = RH.Between.Using journal journal H
  One = λ (_ : Unit) → Unit
  close : I.Tail One One
  close x y s a = P.ret a

  module At (s : I.State tt tt) where
    run : P.Program One tt → P.Program One tt
    run p = I.runWith p s close

    prefix : (p t : P.Program One tt) →
             Σ[ extra ∈ List Bool ] word (run (P.bind p (λ _ _ → t))) ≡ word (run p) ++ extra
    prefix p t = word (next tt (output parked)) ,
      (cong word (I.source-bind p (λ _ _ → t) s close ∙ sym (I.target-bind p s save next))
       ∙ word-bind parked next ∙ cong (_++ word (next tt (output parked))) (sym before))
      where
      State = λ (w : Unit) → I.State tt w
      save : I.Tail One State
      save x y st _ = P.ret st
      parked = I.runWith p s save
      next : (w : Unit) → State w → P.Program One w
      next y st = I.runWith t st close
      finish : (w : Unit) → State w → P.Program One w
      finish y _ = P.ret tt
      before : word (run p) ≡ word parked
      before = cong word (sym (I.target-bind p s save finish)) ∙ word-bind parked finish ∙ ++-unit-r _

    -- The observer sees only the ordered target requests. It cannot
    -- inspect private state, final values, or intermediate source code.
    impossible : ((p : P.Program One tt) → word (run p) ≡ word (reverse One p)) → ⊥
    impossible agrees = true≢false (cong first bad)
      where
      singleton = emit {A = One} (false ∷ []) tt
      tail = emit {A = One} (true ∷ []) tt
      fork = P.bind singleton (λ _ _ → tail)
      extra = fst (prefix singleton tail)
      bad : true ∷ false ∷ [] ≡ false ∷ extra
      bad = sym (agrees fork) ∙ snd (prefix singleton tail) ∙ cong (_++ extra) (agrees singleton)
      first : List Bool → Bool
      first [] = false
      first (x ∷ xs) = x
