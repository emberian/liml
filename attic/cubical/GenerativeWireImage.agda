{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireImage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotatedRequest as A
import GenerativeAnnotatedScope as S
import GenerativeWire as W
import GenerativeWireScope as Scope
import GenerativeWireRequest as R

record Image : Type where
  constructor image
  field
    spine : L.Ctx
    declarations : List W.RawForm
    code : R.Packet

-- The four judgments below depend on the declarations and program, even
-- when distinct proofs admit the same telescope at a vat. Reconstructing
-- a receiver receipt requires exactly these fields under its own valid cut.
module Fields {Γ} (T : G.Tel Γ) (d : A.Operands Γ) where
  open A.Operands d
  Next = G.snoc T (G.reply (N.term key))
  Good = A.Fits T G.name key × A.Fits T (G.reply (N.term key)) permit ×
    A.Fits Next G.name destination × A.Fits Next (G.reply (N.term destination)) callback

  seal : (V : G.Valid T) → Good → A.At.Receipt T V d
  seal V (k , w , h , c) = A.At.checked {T = T} {valid = V} {d = d} k w h c

  read : (V : G.Valid T) → A.At.Receipt T V d → Good
  read V r = checked-key , checked-permit , checked-destination , checked-callback
    where open A.At.Receipt T V d r

Body : ∀ {Γ} → S.ScopeCode Γ → R.Packet → Type
Body {Γ} s w = Σ[ d ∈ A.Operands Γ ] (R.emit d ≡ w) × Fields.Good (S.scope s) d

body : ∀ {Γ} (s : S.ScopeCode Γ) → S.Well s → (w : R.Packet) → Dec (Body s w)
body s h w with R.At.opening (S.scope s) (S.valid s h) w
... | no bad = no (λ { (d , p , g) → bad (R.At.opened d p (Fields.seal (S.scope s) d (S.valid s h) g)) })
... | yes (R.At.opened d p r) = yes (d , p , Fields.read (S.scope s) d (S.valid s h) r)

-- A cold caller supplies only a spine, an independent declaration list
-- and four unindexed trees. A denial rules out every admitted parse.
record Origin (im : Image) : Type where
  constructor origin
  field
    scope : S.ScopeCode (Image.spine im)
    declarations : Scope.emitScope scope ≡ Image.declarations im
    formed : S.Well scope
    operands : A.Operands (Image.spine im)
    exact : R.emit operands ≡ Image.code im
    checked : Fields.Good (S.scope scope) operands

  valid = S.valid scope formed
  opening : R.At.Opening (S.scope scope) valid (Image.code im)
  opening = R.At.opened operands exact (Fields.seal (S.scope scope) operands valid checked)

open-image : (im : Image) → Dec (Origin im)
open-image (image Γ xs w) with Scope.scopeAt Γ xs
... | no bad = no (λ { (origin s p h _ _ _) → bad (s , p , h) })
... | yes (s , p , h) with body s h w
...   | yes (d , q , g) = yes (origin s p h d q g)
...   | no bad = no (λ { (origin s′ q _ d e g) →
  bad (subst (λ j → Body j w) (Scope.uniqueScope s′ s (q ∙ sym p)) (d , e , g)) })
