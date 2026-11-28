{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeClosureCheckpoint where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; rev)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as Scope
import GenerativeAnnotatedMap as M
import GenerativeAnnotation as N
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeWire as Raw
import GenerativeWireImage as I
import GenerativeNativeImage as Native
import GenerativeNativeCaptureConversion as A
import GenerativeNativeClosureImage as C
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as Step

module At {im Δ decls args} (h : C.Capture im Δ decls args)
  {p} {t : N.ExprCode (I.Image.spine im) L.key} (e : Step.Step p (Key.original-key (C.Capture.origin h)) t) where
  private
    module H = C.Capture h
    module Saved = Key.Saved (Key.paused H.origin t e)
    module Compile = A.Capture {T = Scope.scope H.Src.scope} {U = Scope.scope H.target} (M.terms H.map) H.fit

  restored = Compile.close Saved.source

  private
    converted : A.Conversion H.source Saved.source
    converted = A.converts Saved.direct-key L.eq-refl L.eq-refl L.eq-refl

  selectors : (g : Q.Ground Δ) → Q.lower g H.installed ≡ Q.lower g restored
  selectors g = Compile.selectors g H.source Saved.source converted

  image : (g : Q.Ground Δ) (ρ : Store.D.Env Δ) (home : Bool) (route : List Bool) →
    Native.packet g H.valid H.installed ρ home route ≡ Native.packet g H.valid restored ρ home route
  image g = Compile.image g H.valid H.source Saved.source converted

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
