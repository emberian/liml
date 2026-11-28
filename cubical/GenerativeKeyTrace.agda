{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; rev)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
import PureLambdaSyntax as L
import PureLambdaDirected as P
import GenerativeAnnotation as N
import GenerativeWire as Raw
import GenerativeWireImage as I
import GenerativeKeyCursorCodec as Wire
import GenerativeKeyContraction as K
import GenerativeKeyCheckpoint as Park
import GenerativeGroundSelectors as Q
import GenerativeNativeImage as Native

record Stop : Type where
  constructor stop
  field occurrence stored : List ℕ

code : ∀ {Γ a} → N.ExprCode Γ a → List ℕ
code t = Wire.encode (Raw.emitE t)

-- Each recorded intermediate must be exactly the addressed step's output.
-- The next step runs on that output, so the final endpoint alone cannot
-- license stale or skipped intermediate entries.
data Steps {Γ a} : List Stop → N.ExprCode Γ a → N.ExprCode Γ a → Type where
  done : ∀ {u} → Steps [] u u
  more : ∀ {p w ss u v z} → K.Step p u v → code v ≡ w →
    Steps ss v z → Steps (stop p w ∷ ss) u z

append : ∀ {Γ a} {x y z : N.ExprCode Γ a} {xs ys} →
  Steps xs x y → Steps ys y z → Steps (xs ++ ys) x z
append done t = t
append (more e eq s) t = more e eq (append s t)

directed : ∀ {Γ a} {x y : N.ExprCode Γ a} {ss} →
  Steps ss x y → P.Step (N.term x) (N.term y)
directed done = P.stay
directed (more e _ s) = P.chain (K.directed e) (directed s)

Trail : {im : I.Image} (o : I.Origin im) → List Stop → Type
Trail {im} o ss = Σ[ v ∈ N.ExprCode (I.Image.spine im) L.key ] Steps ss (Park.original-key o) v

-- The same replay applies to open functions and products in interior nodes.
read : ∀ {Γ a} (u : N.ExprCode Γ a) (ss : List Stop) →
  Maybe (Σ[ v ∈ N.ExprCode Γ a ] Steps ss u v)
read u [] = just (u , done)
read u (stop p w ∷ ss) with K.step p u
... | nothing = nothing
... | just (v , e) with discreteList discreteℕ (code v) w
...   | no _ = nothing
...   | yes exact = map-Maybe (λ { (z , tail) → z , more e exact tail }) (read v ss)

verify : (im : I.Image) (o : I.Origin im) (ss : List Stop) → Maybe (Trail o ss)
verify im o = read (Park.original-key o)

module Closed {im} (o : I.Origin im) {ss} (t : Trail o ss) where
  open Park.Endpoint o (fst t) (directed (snd t)) public

achieve-words : (im : I.Image) → List Stop → List ℕ → List ℕ
achieve-words im ss p with I.open-image im
... | no _ = []
... | yes o with verify im o ss
...   | nothing = []
...   | just (u , _) with K.step p u
...     | nothing = []
...     | just (v , _) = code v

resume-words : (im : I.Image) → Q.Ground (I.Image.spine im) →
  List Stop → List ℕ → Bool → List Bool → List ℕ
resume-words im g ss values home route with I.open-image im
... | no _ = []
... | yes o with verify im o ss | Native.read-world g (rev values)
...   | just t | just (Native.world ρ) = Native.packet g (I.Origin.valid o) (Closed.source o t) ρ home route
...   | _ | _ = []
