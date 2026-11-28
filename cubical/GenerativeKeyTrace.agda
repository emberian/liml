{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTrace where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; rev)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe using (Maybe; nothing; just; map-Maybe; just-inj)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete→isSet)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.Sigma.Base using (_×_)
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

private
  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing k = nothing
  bind (just x) k = k x

  certain : ∀ {A : Type} (d : Dec A) → isProp A → (x : A) → d ≡ yes x
  certain (yes y) prop x = cong yes (prop y x)
  certain (no contra) prop x = rec (contra x)

  One : ∀ {Γ a} → N.ExprCode Γ a → Stop → Type
  One {Γ} {a} u (stop p w) = Σ[ v ∈ N.ExprCode Γ a ] K.Step p u v × (code v ≡ w)

  accepted : ∀ {Γ a p w} {u v : N.ExprCode Γ a} → K.Step p u v →
    Dec (code v ≡ w) → Maybe (One u (stop p w))
  accepted e (no _) = nothing
  accepted {v = v} e (yes q) = just (v , e , q)

  select : ∀ {Γ a} (u : N.ExprCode Γ a) (s : Stop) → Maybe (One u s)
  select u (stop p w) = bind (K.step p u) λ { (v , e) → accepted e (discreteList discreteℕ (code v) w) }

  select-computes : ∀ {Γ a p w} {u v : N.ExprCode Γ a} (e : K.Step p u v) (q : code v ≡ w) →
    select u (stop p w) ≡ just (v , e , q)
  select-computes {w = w} {v = v} e q =
    cong (λ m → bind m λ { (z , d) → accepted d (discreteList discreteℕ (code z) w) }) (K.computes e)
    ∙ cong (accepted e) (certain (discreteList discreteℕ (code v) w) (Discrete→isSet (discreteList discreteℕ) _ _) q)

-- The same replay applies to open functions and products in interior nodes.
read : ∀ {Γ a} (u : N.ExprCode Γ a) (ss : List Stop) →
  Maybe (Σ[ v ∈ N.ExprCode Γ a ] Steps ss u v)
read u [] = just (u , done)
read u (stop p w ∷ ss) = bind (select u (stop p w)) λ { (v , e , q) →
  map-Maybe (λ { (z , tail) → z , more e q tail }) (read v ss) }

read-computes : ∀ {Γ a ss} {u v : N.ExprCode Γ a} (trail : Steps ss u v) →
  read u ss ≡ just (v , trail)
read-computes done = refl
read-computes (more {ss = ss} e q tail) =
  cong (λ m → bind m λ { (v , h , r) → map-Maybe (λ { (z , t) → z , more h r t }) (read v ss) })
    (select-computes e q)
  ∙ cong (map-Maybe (λ { (z , t) → z , more e q t })) (read-computes tail)

-- A verified suffix can be installed after an already suspended prefix.
-- The prefix length fixes the split and its program, including annotations.
split : ∀ {Γ a} {u z : N.ExprCode Γ a} (xs ys : List Stop) → Steps (xs ++ ys) u z →
  Σ[ v ∈ N.ExprCode Γ a ] Steps xs u v × Steps ys v z
split {u = u} [] ys t = u , done , t
split (stop p w ∷ xs) ys (more e q tail) with split xs ys tail
... | v , before , after = v , more e q before , after

unique-end : ∀ {Γ a ss} {u v z : N.ExprCode Γ a} → Steps ss u v → Steps ss u z → v ≡ z
unique-end t t′ = cong fst (just-inj _ _ (sym (read-computes t) ∙ read-computes t′))

replay-joined : ∀ {Γ a} {u v z : N.ExprCode Γ a} {xs ys} (t : Steps xs u v) (t′ : Steps ys v z) →
  read u (xs ++ ys) ≡ just (z , append t t′)
replay-joined t t′ = read-computes (append t t′)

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
