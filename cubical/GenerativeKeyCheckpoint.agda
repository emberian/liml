{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyCheckpoint where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; _∷_; rev; _++_; length; map)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
import PureLambdaSyntax as L
import PureLambdaDirected as P
import GenerativeAnnotation as N
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as Scope
import GenerativeReadback as Read
import GenerativeRequestSource as S
import GenerativeTelescope as G
import GenerativeTelescopeContext as C
import GenerativeWire as Raw
import GenerativeWireImage as W
import GenerativeWirePacket as Packet
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeGroundOwnership as Own
import GenerativeNativeImage as Native
import GenerativeKeyContraction as K
import GenerativeKeyCursorCodec as Wire

original-key : {im : W.Image} → W.Origin im → N.ExprCode (W.Image.spine im) L.key
original-key o = A.Operands.key (W.Origin.operands o)

record Paused (im : W.Image) (p : List ℕ) : Type where
  constructor paused
  field
    origin : W.Origin im
    residual : N.ExprCode (W.Image.spine im) L.key
    edge : K.Step p (original-key origin) residual

-- Full source admission precedes the contraction. In particular, eliminating
-- an ignored argument cannot authorize its missing lexical declaration.
park : (im : W.Image) (p : List ℕ) → Maybe (Paused im p)
park im p with W.open-image im
... | no _ = nothing
... | yes o = map-Maybe (λ { (t , e) → paused o t e }) (K.step p (original-key o))

module Endpoint {im} (origin : W.Origin im) (residual : N.ExprCode (W.Image.spine im) L.key)
  (reduction : P.Step (N.term (original-key origin)) (N.term residual)) where
  private module O = W.Origin origin
  T = Scope.scope O.scope
  original : S.Request T
  original = Packet.At.Opening.request O.opening
  private module F = S.Request original

  key = N.term residual
  code = Raw.emitE residual
  words = Wire.encode code
  direct-key : F.key L.≈ key
  direct-key = P.equation reduction

  key-typed : G.Has T G.name key
  key-typed = Read.preserves O.valid reduction F.key-typed

  -- Regraft the suspended continuation under the new dependent binder.
  -- These are transported derivations of precisely the original permit,
  -- destination and callback. Only the request key took a reduction step.
  receiving = G.snoc T (G.reply key)
  rebind : F.receiving C.≋ receiving
  rebind = C.same-snoc (C.ctx-refl T) (G.eq-reply direct-key)
  private
    move : ∀ {a} {A : G.Ty (W.Image.spine im L.▻ L.ticket) a} {u} →
      G.Has F.receiving A u → G.Has receiving A u
    move = C.retelescopeHas (G.snocV O.valid (G.replyF F.key-typed)) rebind

  source : S.Request T
  source = S.ask key F.permit key-typed
    (G.conv (G.eq-reply direct-key) (G.replyF key-typed) F.permit-typed)
    F.destination F.callback (move F.destination-typed) (move F.callback-typed)

  same-closure : (g : Q.Ground (W.Image.spine im)) → Q.lower g original ≡ Q.lower g source
  same-closure g i = Q.slots (owner i) old.permit old.destination old.callback
    where
    module old = Q.Slots (Q.lower g original)
    owner = Q.key-unique _ _ (L.eq-trans (L.eq-sym (Q.key-eq g F.key)) (L.eq-trans direct-key (Q.key-eq g key)))

  image-stable : (g : Q.Ground (W.Image.spine im)) (ρ : Store.D.Env (W.Image.spine im))
    (home : Bool) (route : List Bool) →
    Native.packet g O.valid original ρ home route ≡ Native.packet g O.valid source ρ home route
  image-stable g ρ home route = cong (λ u → Q.words u ++ (Native.bit home ∷ length route ∷
    (map Native.bit route ++ (Store.width shape ∷ Store.rows shape ρ)))) (same-closure g)
    where shape = Own.lower-layout g T

  same-residue : (t : Raw.RawTerm) → Wire.encode t ≡ words → t ≡ code
  same-residue t = Wire.encode-inj

  resume : Q.Ground (W.Image.spine im) → (stored values : List ℕ) → Bool → List Bool → List ℕ
  resume g stored values home route with discreteList discreteℕ stored words | Native.read-world g (rev values)
  ... | yes _ | just (Native.world ρ) = Native.packet g O.valid source ρ home route
  ... | _ | _ = []

module Saved {im p} (s : Paused im p) where
  open Endpoint (Paused.origin s) (Paused.residual s) (K.directed (Paused.edge s)) public

park-words : (im : W.Image) → List ℕ → List ℕ
park-words im p with park im p
... | nothing = []
... | just s = Saved.words s

resume-words : (im : W.Image) → Q.Ground (W.Image.spine im) →
  (occurrence stored values : List ℕ) → Bool → List Bool → List ℕ
resume-words im g occurrence stored values home route with park im occurrence
... | nothing = []
... | just s = Saved.resume s g stored values home route
