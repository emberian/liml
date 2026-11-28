{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePublishedTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.List.Properties using (discreteList; cons-inj₁; cons-inj₂)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ; znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ-contractSnd)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeWire as W
import GenerativeWirePacket as Packet
import GenerativeWireImage as I
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T
import GenerativeNativeClosureImage as C
import GenerativeNativeClosureTrace as Run
import GenerativeNativeImage as Native

-- These are the publication's ordered JSON "steps" entries, each giving
-- exactly its occurrence and its recorded intermediate word stream.
Words = List ℕ
History = List (Words × Words)

view : List T.Stop → History
view = map (λ s → T.Stop.occurrence s , T.Stop.stored s)

private
  restore : History → List T.Stop
  restore = map (λ s → T.stop (fst s) (snd s))

  undo : (ss : List T.Stop) → restore (view ss) ≡ ss
  undo [] = refl
  undo (T.stop p w ∷ ss) = cong (T.stop p w ∷_) (undo ss)

  words-set : isSet Words
  words-set = Discrete→isSet (discreteList discreteℕ)

module Source {im} (o : I.Origin im) where
  -- At fixed source there is only one *syntactic replay* of a given list
  -- of stops, as the checker computes each supplied semantic-free step.
  Authored = Σ[ ss ∈ List T.Stop ] T.Trail o ss

  replay-unique : (ss : List T.Stop) → isProp (T.Trail o ss)
  replay-unique ss a b = just-inj a b (sym (T.read-computes (snd a)) ∙ T.read-computes (snd b))

  recover : (a b : Authored) → view (fst a) ≡ view (fst b) → a ≡ b
  recover a b p = Σ≡Prop replay-unique (sym (undo (fst a)) ∙ cong restore p ∙ undo (fst b))

module Publication {im Δ decls args} (h : C.Capture im Δ decls args)
  (g : Q.Ground Δ) (ρ : Store.D.Env Δ) (home : Bool) (route : List Bool) where
  private module H = C.Capture h
  module RunAt = Source H.origin

  normalized = Native.packet g H.valid H.installed ρ home route

  outcome : RunAt.Authored → Words
  outcome (_ , trail) = Native.packet g H.valid (Run.At.restored h trail) ρ home route

  settles : (s : RunAt.Authored) → outcome s ≡ normalized
  settles (_ , trail) = sym (Run.At.image h trail g ρ home route)

  -- Closing over new higher-order source programs and running at a new cut
  -- still preserves the full space of replayable histories above this plan.
  -- Output equality alone supplies no information about their schedule.
  plan-fiber : (Σ[ s ∈ RunAt.Authored ] (outcome s ≡ normalized)) ≃ RunAt.Authored
  plan-fiber = Σ-contractSnd (λ s → settles s , λ p → words-set _ _ (settles s) p)

  observe : RunAt.Authored → History × Words
  observe s = view (fst s) , outcome s

  -- This concerns the preimage committed by a publishing vat. Hashes and
  -- remote custody are checked by the host. No hash injectivity is assumed.
  reflects : (a b : RunAt.Authored) → observe a ≡ observe b → a ≡ b
  reflects a b eq = RunAt.recover a b (cong fst eq)

-- Two independent, interior key reductions can run in either order. Both
-- ordered lists really replay to the SAME annotated residual, not just to
-- convertible output. The visible operation addresses distinguish them.
module PairOrder {Γ b p q} {x x′ : N.ExprCode Γ L.key} {y y′ : N.ExprCode Γ b}
  (B : N.FormCode (Γ L.▻ L.key) b) (left : K.Step p x x′) (right : K.Step q y y′) where

  start = N.firstC (N.pairC B x y)
  finish = N.firstC (N.pairC B x′ y′)
  l = 0 ∷ 0 ∷ p
  r = 0 ∷ 1 ∷ q
  lr = T.stop l (T.code (N.firstC (N.pairC B x′ y))) ∷ T.stop r (T.code finish) ∷ []
  rl = T.stop r (T.code (N.firstC (N.pairC B x y′))) ∷ T.stop l (T.code finish) ∷ []

  left-first : T.Steps lr start finish
  left-first = T.more (K.first (K.left left)) refl (T.more (K.first (K.right right)) refl T.done)

  right-first : T.Steps rl start finish
  right-first = T.more (K.first (K.right right)) refl (T.more (K.first (K.left left)) refl T.done)

  distinct : view lr ≡ view rl → ⊥
  distinct p = znots (cons-inj₁ (cons-inj₂ (cong fst (cons-inj₁ p))))

  -- These verified histories can be submitted with any capture whose
  -- origin key has this syntax, including a freshly supplied larger cut.
  module InImage (decls : List W.RawForm) (frame : Packet.Packet)
    (o : I.Origin (I.image Γ decls frame)) (key : Key.original-key o ≡ start) where

    first-replay : T.Trail o lr
    first-replay = finish , subst (λ t → T.Steps lr t finish) (sym key) left-first

    second-replay : T.Trail o rl
    second-replay = finish , subst (λ t → T.Steps rl t finish) (sym key) right-first
