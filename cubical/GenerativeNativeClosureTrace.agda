{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeClosureTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; rev)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as Scope
import GenerativeAnnotatedMap as M
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeWire as Raw
import GenerativeWireImage as I
import GenerativeNativeImage as Native
import GenerativeNativeClosureImage as C
import GenerativeNativeCaptureConversion as A
import GenerativeKeyTrace as Trace

module At {im Δ decls args} (h : C.Capture im Δ decls args) {stops}
  (trail : Trace.Trail (C.Capture.origin h) stops) where
  private
    module H = C.Capture h
    module End = Trace.Closed H.origin trail
    module Compile = A.Capture {T = Scope.scope H.Src.scope} {U = Scope.scope H.target} (M.terms H.map) H.fit

  restored = Compile.close End.source

  -- The paid guard at the origin admits the entire trail before the capture
  -- runs. End.source regrafts its warrant and continuation at the final key.
  private
    converted : A.Conversion H.source End.source
    converted = A.converts End.direct-key L.eq-refl L.eq-refl L.eq-refl

  selectors : (g : Q.Ground Δ) → Q.lower g H.installed ≡ Q.lower g restored
  selectors g = Compile.selectors g H.source End.source converted

  image : (g : Q.Ground Δ) (ρ : Store.D.Env Δ) (home : Bool) (route : List Bool) →
    Native.packet g H.valid H.installed ρ home route ≡ Native.packet g H.valid restored ρ home route
  image g = Compile.image g H.valid H.source End.source converted

  resume : (g : Q.Ground Δ) (values : List ℕ) (home : Bool) (route : List Bool) → List ℕ
  resume g values home route with Native.read-world g (rev values)
  ... | nothing = []
  ... | just (Native.world ρ) = Native.packet g H.valid restored ρ home route

-- Full source typing runs once inside open-capture. Every intermediate
-- occurrence and its recorded residual is checked at that same origin.
-- Values and the full external clock belong to the independently supplied cut.
resume-words : ∀ {Δ} (im : I.Image) (g : Q.Ground Δ) (decls : List Raw.RawForm)
  (args : List Raw.RawTerm) (stops : List Trace.Stop) (values : List ℕ) (home : Bool)
  (route : List Bool) → List ℕ
resume-words {Δ} im g decls args stops values home route with C.open-capture im Δ decls args
... | no _ = []
... | yes h with Trace.verify im (C.Capture.origin h) stops
...   | nothing = []
...   | just trail = At.resume h trail g values home route
