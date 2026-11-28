{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeClosureImage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; []; rev)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeGroundSelectors as Q
import GenerativeAnnotatedScope as S
import GenerativeAnnotatedMap as M
import GenerativeWire as W
import GenerativeWireScope as Wire
import GenerativeWireImage as I
import GenerativeWirePacket as R
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSubstitution as Move
import GenerativeNativeImage as Image

-- The old four programs and their full dependent scope are untrusted.
-- Independently, the target supplies its own declarations and a written
-- replacement for *each* source slot, including functions and pairs.
record Capture (im : I.Image) (Δ : L.Ctx) (decls : List W.RawForm) (args : List W.RawTerm) : Type where
  constructor capture
  field
    origin : I.Origin im
    target : S.ScopeCode Δ
    target-exact : Wire.emitScope target ≡ decls
    target-formed : S.Well target
    map : M.Args Δ (I.Image.spine im)
    map-exact : Wire.emitArgs map ≡ args
    map-paid : M.Paid (S.scope (I.Origin.scope origin)) (S.scope target) map

  module Src = I.Origin origin
  source = R.At.Opening.request Src.opening
  valid = S.valid target target-formed
  fit : Z.SubFit (S.scope Src.scope) (S.scope target) (M.terms map)
  fit = M.formMap map Src.valid valid map-paid
  installed = Move.substitute {T = S.scope Src.scope} {S.scope target} (M.terms map) fit source

private
  checked-map : {Γ Δ : L.Ctx} (s : S.ScopeCode Γ) (t : S.ScopeCode Δ) (ok : S.Well t)
    (args : List W.RawTerm) → Dec (Σ[ m ∈ M.Args Δ Γ ] (Wire.emitArgs m ≡ args) × M.Paid (S.scope s) (S.scope t) m)
  checked-map {Γ} {Δ} s t ok args = Wire.checkUnique args (Wire.decodeArgs Γ Δ args)
    Wire.uniqueArgs (M.Paid (S.scope s) (S.scope t)) (M.check (S.scope s) (S.valid t ok))

  -- Two parses of the source or target may carry different witnesses.
  -- Exactness of the declarations suffices to align their type codes.
  align : ∀ {im Δ decls args} (o : I.Origin im) (t : S.ScopeCode Δ) (p : Wire.emitScope t ≡ decls)
    (h : Capture im Δ decls args) →
    M.Paid (S.scope (I.Origin.scope o)) (S.scope t) (Capture.map h)
  align o t p h = transport (λ i → M.Paid (S.scope (f i)) (S.scope (g i)) H.map) H.map-paid
    where
    module H = Capture h
    f = Wire.uniqueScope H.Src.scope (I.Origin.scope o) (H.Src.declarations ∙ sym (I.Origin.declarations o))
    g = Wire.uniqueScope H.target t (H.target-exact ∙ sym p)

open-capture : (im : I.Image) (Δ : L.Ctx) (decls : List W.RawForm) (args : List W.RawTerm) →
  Dec (Capture im Δ decls args)
open-capture im Δ decls args with I.open-image im
... | no bad = no (λ h → bad (Capture.origin h))
... | yes o with Wire.scopeAt Δ decls
...   | no bad = no (λ h → bad (Capture.target h , Capture.target-exact h , Capture.target-formed h))
...   | yes (t , p , ok) with checked-map (I.Origin.scope o) t ok args
...     | no bad = no (λ h → bad (Capture.map h , Capture.map-exact h , align o t p h))
...     | yes (m , e , w) = yes (capture o t p ok m e w)

-- Raw CLI entry. Only the target is ground. An invalid source, forged
-- function body, ill-scoped substitution or world of the wrong length
-- cannot issue a partially constructed image.
open-words : ∀ {Δ} (im : I.Image) (g : Q.Ground Δ) (decls : List W.RawForm)
  (args : List W.RawTerm) (values : List ℕ) (home : Bool) (route : List Bool) → List ℕ
open-words {Δ} im g decls args values home route with open-capture im Δ decls args | Image.read-world g (rev values)
... | yes h | just (Image.world ρ) = Image.packet g (Capture.valid h) (Capture.installed h) ρ home route
... | _ | _ = []
