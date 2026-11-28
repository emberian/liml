{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTraceObserver where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as Scope
import GenerativeWireImage as I
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T
import GenerativeTraceResident as Resident
import GenerativeGroundSelectors as Ground
import GenerativeGroundStore as Store
import GenerativeNativeImage as Native

-- An indexed read of an addressed operation in its publication's preimage.
-- Both indices start at zero. The flag distinguishes missing from child 0.
Readout = Bool × ℕ

field-at : ℕ → List ℕ → Readout
field-at i [] = false , 0
field-at zero (x ∷ xs) = true , x
field-at (suc i) (x ∷ xs) = field-at i xs

trace-child : ℕ × ℕ → List T.Stop → Readout
trace-child indices [] = false , 0
trace-child (zero , j) (s ∷ ss) = field-at j (T.Stop.occurrence s)
trace-child (suc i , j) (s ∷ ss) = trace-child (i , j) ss

-- The runnable trace-choice source writes (id id) (id captured-name).
-- Both eligible positions are genuine beta-redexes. After two steps
-- the same as-yet uncontracted application remains in either archive.
module Application {Γ} (name : N.ExprCode Γ L.key) where
  private
    ident : N.ExprCode Γ (L.key L.⇒ L.key)
    ident = N.lamC N.nameC (N.varC L.vz)
    higher : N.ExprCode Γ ((L.key L.⇒ L.key) L.⇒ (L.key L.⇒ L.key))
    higher = N.lamC (N.piC N.nameC N.nameC) (N.varC L.vz)
    fun = N.appC higher ident
    arg = N.appC ident name
  start = N.appC fun arg
  end = N.appC ident name
  private
    st : ℕ → N.ExprCode Γ L.key → T.Stop
    st i u = T.stop (i ∷ []) (T.code u)
  lr = st 0 (N.appC ident arg) ∷ st 1 end ∷ []
  rl = st 1 (N.appC fun name) ∷ st 0 end ∷ []
  left-first : T.Steps lr start end
  left-first = T.more (K.function K.βfun) refl (T.more (K.argument K.βfun) refl T.done)
  right-first : T.Steps rl start end
  right-first = T.more (K.argument K.βfun) refl (T.more (K.function K.βfun) refl T.done)

  read-left : trace-child (0 , 0) lr ≡ (true , 0)
  read-left = refl
  read-right : trace-child (0 , 0) rl ≡ (true , 1)
  read-right = refl

module Model {ℓ} (Key Ticket : Type ℓ) (E : Key → Ticket → Type ℓ)
  (F : Key → Type ℓ) (receipt : (k : Key) → Σ Ticket (E k) ≃ F k) where
  private module M = Resident.Model Key Ticket E F receipt using (History; module Program; module ByHistory; module D; module W)
  module P = M.Program using (Program; ret; call; Play)

  module At {im} (o : I.Origin im) (ρ : M.D.Env (I.Image.spine im))
    (η : M.W.WEnv (Scope.scope (I.Origin.scope o)) ρ) (x : Key) (indices : ℕ × ℕ) where

    read : M.History o → Readout
    read h = trace-child indices (fst (lower h))

    -- Each clause is an ordinary interactive continuation. It receives its
    -- lexical destination and that destination's actual paid reply.
    module Choose (A : Key → Type ℓ) (arms : Readout → (k : Key) → F k → P.Program A k) =
      M.ByHistory o ρ η x A (λ h → arms (read h)) using (module Packet)

    private
      Result : Key → Type ℓ
      Result _ = Lift {j = ℓ} Bool

      branches : Readout → (k : Key) → F k → P.Program Result k
      branches (false , _) k v = P.ret (lift false)
      branches (true , zero) k v = P.ret (lift true)
      branches (true , suc _) k v = P.call (k , v , λ _ → k) (λ _ → P.ret (lift false))

    private module Demo = Choose Result branches using (module Packet)

    -- The same first reply is accepted on either history at their common
    -- residual key. In the second history a further independently supplied
    -- response from the callback's destination is necessary to finish.
    module Distinguish {ss ts} {end : N.ExprCode (I.Image.spine im) L.key}
      (s : T.Steps ss (Key.original-key o) end) (t : T.Steps ts (Key.original-key o) end)
      (left : trace-child indices ss ≡ (true , 0))
      (right : trace-child indices ts ≡ (true , 1)) where

      hs : M.History o
      hs = lift (ss , end , s)
      ht : M.History o
      ht = lift (ts , end , t)
      private module S = Demo.Packet hs using (finish; route; paid)
      private module U = Demo.Packet ht using (finish; route; paid)

      first-key : S.route i1 ≡ U.route i1
      first-key = refl

      module Deliver (v : F (S.route i1)) where
        source = snd (snd S.finish) v
        target = snd (snd U.finish) v

        -- Both callbacks have their own actual output warrant at this cut.
        -- Expose which paid follow-up the second continuation issues.
        returns : source ≡ branches (true , 0) (fst (snd S.finish) v) (S.paid v)
        returns = cong (λ obs → branches obs (fst (snd S.finish) v) (S.paid v)) left

        asks : target ≡ branches (true , 1) (fst (snd U.finish) v) (U.paid v)
        asks = cong (λ obs → branches obs (fst (snd U.finish) v) (U.paid v)) right

        left-plays : P.Play source ≃ Unit*
        left-plays = pathToEquiv (cong P.Play returns)

        right-plays : P.Play target ≃ (F (fst (snd U.finish) v) × Unit*)
        right-plays = pathToEquiv (cong P.Play asks)

        private
          awaits : ∀ {k} → P.Program Result k → Bool
          awaits (P.ret _) = false
          awaits (P.call _ _) = true

        observably-distinct : awaits target ≡ awaits source → ⊥
        observably-distinct same = true≢false
          (sym (cong awaits asks) ∙ same ∙ cong awaits returns)

    -- The ordinary ground image records the same four operands, clock and
    -- closed world in either order. Each history ran at the exact same cut.
    module AtCut (g : Ground.Ground (I.Image.spine im))
      (world : Store.D.Env (I.Image.spine im)) (home : Bool) (clock : List Bool) where
      outcome : M.History o → List ℕ
      outcome h = Native.packet g (I.Origin.valid o) (T.Closed.source o (snd (lower h))) world home clock
      same-plan : (a b : M.History o) → outcome a ≡ outcome b
      same-plan a b = sym (T.Closed.image-stable o (snd (lower a)) g world home clock)
        ∙ T.Closed.image-stable o (snd (lower b)) g world home clock

      no-plan-only-observer : (a b : M.History o) → read a ≡ (true , 0) →
        read b ≡ (true , 1) → (predict : List ℕ → Readout) →
        ((h : M.History o) → predict (outcome h) ≡ read h) → ⊥
      no-plan-only-observer a b left right predict adequate = znots (cong snd
        (sym left ∙ sym (adequate a) ∙ cong predict (same-plan a b) ∙ adequate b ∙ right))

  module ApplicationInImage {im} (o : I.Origin im) (name : N.ExprCode (I.Image.spine im) L.key)
    (entry : Key.original-key o ≡ Application.start name)
    (ρ : M.D.Env (I.Image.spine im)) (η : M.W.WEnv (Scope.scope (I.Origin.scope o)) ρ) (x : Key) where
    private
      module A = Application name
      module Run = At o ρ η x (0 , 0) using (module Distinguish)
      replay : ∀ {stops} → T.Steps stops A.start A.end → T.Steps stops (Key.original-key o) A.end
      replay = subst (λ k → T.Steps _ k A.end) (sym entry)
    open Run.Distinguish (replay A.left-first) (replay A.right-first) A.read-left A.read-right public


    module NativeCut (g : Ground.Ground (I.Image.spine im))
      (world : Store.D.Env (I.Image.spine im)) (home : Bool) (clock : List Bool) where
      private module Cut = At.AtCut o ρ η x (0 , 0) g world home clock
      same-image : Cut.outcome hs ≡ Cut.outcome ht
      same-image = Cut.same-plan hs ht

      no-factor : (predict : List ℕ → Readout) →
        ((h : M.History o) → predict (Cut.outcome h) ≡ At.read o ρ η x (0 , 0) h) → ⊥
      no-factor = Cut.no-plan-only-observer hs ht A.read-left A.read-right
