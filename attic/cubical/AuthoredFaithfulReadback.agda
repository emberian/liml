{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredFaithfulReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false; false≢true)
import Cubical.Data.Empty.Base as Empty
import AuthoredResponseTree as T
import AuthoredResidentBehavior as B
import InternalOperationResident as Resident

open Resident.Example using (module P; Wire; Answer)

module For {a l} {A : Bool → Type a} {Leaf : Type l}
           (read : (w : Bool) → A w → Leaf)
           (injective : ∀ w {x y} → read w x ≡ read w y → x ≡ y) where
  private
    module R = B.Readback read
    Code = T.Tree Wire Leaf

    asks : Code → Bool
    asks (T.done _) = false
    asks (T.ask _ _ _ _ _) = true

    label : Leaf → Code → Leaf
    label _ (T.done v) = v
    label d (T.ask _ _ _ _ _) = d

    command : Wire → Code → Wire
    command c (T.done _) = c
    command _ (T.ask c _ _ _ _) = c

    child : Answer → Code → Code
    child _ t@(T.done _) = t
    child (b , lift t) (T.ask _ ff ft tf tt) = T.branch (b , t) ff ft tf tt

    K : Wire → Type a
    K c = Answer → P.Program A (fst c)

    kids : ∀ {w} (c : Wire) (k g : K c) →
      R.normal (P.call {x = w} c k) ≡ R.normal (P.call {x = w} c g) →
      (v : Answer) → R.normal (k v) ≡ R.normal (g v)
    kids c k g h (false , lift false) = cong (child (false , lift false)) h
    kids c k g h (false , lift true)  = cong (child (false , lift true)) h
    kids c k g h (true  , lift false) = cong (child (true  , lift false)) h
    kids c k g h (true  , lift true)  = cong (child (true  , lift true)) h

  -- Equal wire commands have equal destination cuts. Bring the second
  -- continuation back to the first command before comparing its branches.
  -- A leaf supplies its own witness, even when other cuts have no returns.
  faithful : ∀ {w} (p q : P.Program A w) → R.normal p ≡ R.normal q → p ≡ q
  faithful {w} (P.ret x) (P.ret y) h = cong P.ret (injective w (cong (label (read w x)) h))
  faithful (P.ret x) (P.call d g) h = Empty.rec (false≢true (cong asks h))
  faithful (P.call c k) (P.ret y) h = Empty.rec (true≢false (cong asks h))
  faithful {w} (P.call c k) (P.call d g) h =
    cong (P.call c) (funExt λ v → faithful (k v) (g′ v) (kids {w} c k g′ aligned v)) ∙ switch
    where
    root : c ≡ d
    root = cong (command c) h
    g′ = subst K (sym root) g
    switch : P.call {x = w} c g′ ≡ P.call d g
    switch i = P.call (root i) (subst-filler K (sym root) g (~ i))
    aligned = h ∙ sym (cong R.normal switch)
