{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceQueryLimits where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeWire as W
import GenerativeWireImage as I
import GenerativeWirePacket as R
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T
import GenerativePublishedTrace as Pub
import GenerativeTraceQueryBasis as Q

private
  -- These are complete raw request packets. Requiring tt below computes
  -- both actual dependent admissions, including permits and callbacks.
  Pass : ∀ {A : Type} → Dec A → Type
  Pass (yes _) = Unit
  Pass (no _) = ⊥

  accept : ∀ {A : Type} (d : Dec A) → Pass d → A
  accept (yes x) _ = x
  accept (no _) impossible = rec impossible

  Γ = (L.∅ L.▻ L.key) L.▻ L.ticket
  name : N.ExprCode Γ L.key
  name = N.varC (L.vs L.vz)
  ident : N.ExprCode Γ (L.key L.⇒ L.key)
  ident = N.lamC N.nameC (N.varC L.vz)
  redex = N.appC ident name

  frame : N.ExprCode Γ L.key → I.Image
  frame u = I.image Γ (W.replyW (W.slotW 0) ∷ W.nameW ∷ [])
    (R.frame (W.emitE u) (W.slotW 0) (W.slotW 2) (W.slotW 0))

  alone : ∀ {im} {o : I.Origin im} {u p} → K.Step p (Key.original-key o) u → Pub.Source.Authored o
  alone {u = u} {p} e = (T.stop p (T.code u) ∷ []) , u , T.more e refl T.done

module Nested where
  image = frame (N.appC ident redex)
  origin : I.Origin image
  origin = accept (I.open-image image) tt
  module H = Pub.Source origin

  empty-run root-run inside-run : H.Authored
  empty-run = [] , Key.original-key origin , T.done
  root-run = alone {o = origin} {u = redex} K.βfun
  inside-run = alone {o = origin} {u = redex} (K.argument K.βfun)

  -- An empty address selects the root. Asking for every child, even at
  -- out-of-bounds rows, cannot see a newly recorded root contraction.
  children-alone-miss-root : (ij : ℕ × ℕ) → Q.ask (Q.child ij) (fst empty-run) ≡ Q.ask (Q.child ij) (fst root-run)
  children-alone-miss-root (zero , _) = refl
  children-alone-miss-root (suc i , _) = refl

  count-separates : Q.ask Q.count (fst empty-run) ≡ Q.ask Q.count (fst root-run) → ⊥
  count-separates = znots

  -- In id (id k), contracting the root or contracting the argument first
  -- gives exactly id k. Even the complete intermediate word vectors and
  -- the number of stops together cannot record which reduction occurred.
  same-count : Q.ask Q.count (fst root-run) ≡ Q.ask Q.count (fst inside-run)
  same-count = refl
  same-residuals : (ij : ℕ × ℕ) → Q.ask (Q.residual ij) (fst root-run) ≡ Q.ask (Q.residual ij) (fst inside-run)
  same-residuals (zero , _) = refl
  same-residuals (suc i , _) = refl

  child-separates : Q.ask (Q.child (0 , 0)) (fst root-run) ≡ Q.ask (Q.child (0 , 0)) (fst inside-run) → ⊥
  child-separates eq = znots (cong snd eq)

module Pair where
  image = frame (N.firstC (N.pairC N.nameC redex redex))
  origin : I.Origin image
  origin = accept (I.open-image image) tt
  module H = Pub.Source origin

  left right : H.Authored
  left = alone {o = origin} {u = N.firstC (N.pairC N.nameC name redex)} (K.first (K.left K.βfun))
  right = alone {o = origin} {u = N.firstC (N.pairC N.nameC redex name)} (K.first (K.right K.βfun))

  -- Symmetric payloads make the transcript shapes equal at every row.
  same-shapes : (i : ℕ) → Q.ask (Q.step i) (fst left) ≡ Q.ask (Q.step i) (fst right)
  same-shapes zero = refl
  same-shapes (suc i) = refl
  different-child : Q.ask (Q.child (0 , 1)) (fst left) ≡ Q.ask (Q.child (0 , 1)) (fst right) → ⊥
  different-child eq = znots (cong snd eq)
