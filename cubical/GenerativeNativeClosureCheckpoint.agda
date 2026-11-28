{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeClosureCheckpoint where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; rev; map; length; _++_)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import PureLambdaStructure as St
import GenerativeAnnotatedMap as M
import GenerativeAnnotatedScope as Scope
import GenerativeAnnotation as N
import GenerativeRequestSubstitution as Move
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeWire as Raw
import GenerativeWireImage as I
import GenerativeNativeImage as Native
import GenerativeNativeClosureImage as C
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as Step

module At {im Δ decls args} (h : C.Capture im Δ decls args)
  {p} {t : N.ExprCode (I.Image.spine im) L.key} (e : Step.Step p (Key.original-key (C.Capture.origin h)) t) where
  private
    module H = C.Capture h
    module Saved = Key.Saved (Key.paused H.origin t e)
    module Src = S.Request H.source
    σ = M.terms H.map

  restored = Move.substitute {T = Scope.scope H.Src.scope} {Scope.scope H.target} σ H.fit Saved.source

  -- Closing either side of the source contraction retains the same native
  -- lexical owner, despite the original key possibly computing with captured
  -- functions and pairs. Warrant and continuation have already been regrafted
  -- by Saved.source before the substitution acts on them.
  selectors : (g : Q.Ground Δ) → Q.lower g H.installed ≡ Q.lower g restored
  selectors g i = Q.slots (owner i) N₀.permit N₀.destination N₀.callback
    where
    module N₀ = Q.Slots (Q.lower g H.installed)
    before = L.substT σ Src.key
    after = L.substT σ Saved.key
    owner : Q.key-slot g before ≡ Q.key-slot g after
    owner = Q.key-unique _ _ (L.eq-trans (L.eq-sym (Q.key-eq g before))
      (L.eq-trans (St.subst-eq σ Saved.direct-key) (Q.key-eq g after)))

  image : (g : Q.Ground Δ) (ρ : Store.D.Env Δ) (home : Bool) (route : List Bool) →
    Native.packet g H.valid H.installed ρ home route ≡ Native.packet g H.valid restored ρ home route
  image g ρ home route = cong (λ slots → Q.words slots ++ (Native.bit home ∷ length route ∷
    (map Native.bit route ++ (Store.width layout ∷ Store.rows layout ρ)))) (selectors g)
    where layout = O.lower-layout g (Scope.scope H.target)

  resume : (g : Q.Ground Δ) (stored values : List ℕ) (home : Bool) (route : List Bool) → List ℕ
  resume g stored values home route with discreteList discreteℕ stored Saved.words | Native.read-world g (rev values)
  ... | yes _ | just (Native.world ρ) = Native.packet g H.valid restored ρ home route
  ... | _ | _ = []

-- Read the untrusted full image AND the typed capture, contract the specified
-- source occurrence, compare its recomputed residual and only then lower the
-- moved request at the target. A caller's route is retained in the image.
resume-words : ∀ {Δ} (im : I.Image) (g : Q.Ground Δ) (decls : List Raw.RawForm)
  (args : List Raw.RawTerm) (occurrence stored values : List ℕ) (home : Bool) (route : List Bool) → List ℕ
resume-words {Δ} im g decls args occurrence stored values home route with C.open-capture im Δ decls args
... | no _ = []
... | yes h with Step.step occurrence (Key.original-key (C.Capture.origin h))
...   | nothing = []
...   | just (t , e) = At.resume h e g stored values home route
