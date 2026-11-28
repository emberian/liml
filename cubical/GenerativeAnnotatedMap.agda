{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedMap where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as A
import GenerativeTelescopeConversion as E
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotation as N
import GenerativeAnnotationCheck as C
import GenerativeAnnotationQuotation as Q
import GenerativeAnnotatedScope as P

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- The old handle determines a position in a finite data structure.
-- The term supplied for that position is scoped at the new cut.
data Args (Δ : L.Ctx) : L.Ctx → Type where
  noArgs : Args Δ L.∅
  entry : Args Δ Γ → N.ExprCode Δ a → Args Δ (Γ L.▻ a)

terms : Args Δ Γ → L.Sub Γ Δ
terms noArgs ()
terms (entry m e) = L.extendS (terms m) (N.term e)

Paid : G.Tel Γ → G.Tel Δ → Args Δ Γ → Type
Paid G.root U noArgs = Unit
Paid (G.snoc T A) U (entry m e) = Paid T U m × N.Okay U e ×
  (N.inferred U e G.≅ G.subTy (terms m) A)

check : (T : G.Tel Γ) {U : G.Tel Δ} → G.Valid U →
  (m : Args Δ Γ) → Dec (Paid T U m)
check G.root V noArgs = yes tt
check (G.snoc T A) {U} V (entry m e) with check T V m
... | no bad = no (λ h → bad (fst h))
... | yes prefix with C.check V e
...   | no bad = no (λ h → bad (fst (snd h)))
...   | yes typed with E.conversion (N.inferred U e) (G.subTy (terms m) A)
...     | no bad = no (λ h → bad (snd (snd h)))
...     | yes eq = yes (prefix , typed , eq)

formMap : ∀ {T : G.Tel Γ} {U : G.Tel Δ} (m : Args Δ Γ) →
  G.Valid T → G.Valid U → Paid T U m → S.SubFit T U (terms m)
formMap noArgs G.rootV W h ()
formMap {T = G.snoc T A} {U} (entry m e) (G.snocV V F) W (p , h , eq) = slots
  where
  full = terms (entry m e)

  prefix : S.SubFit T U (terms m)
  prefix = formMap m V W p

  slots : S.SubFit (G.snoc T A) U full
  slots L.vz = S.retag (sym (A.sub-ren L.wk full A))
    (G.conv eq (S.substituteForm prefix F) (C.typing W e h))
  slots (L.vs v) = S.retag (sym (A.sub-ren L.wk full (G.lookup T v))) (prefix v)

record MapImage (T : G.Tel Γ) (U : G.Tel Δ) (σ : L.Sub Γ Δ) : Type where
  constructor fitted
  field
    code : Args Δ Γ
    erases : Path (L.Sub Γ Δ) (terms code) σ
    paid : Paid T U code

-- A fit for every original variable suffices to serialize the entire
-- map. The next slot's required family can depend on all earlier terms.
quoteMap : (T : G.Tel Γ) {U : G.Tel Δ} (σ : L.Sub Γ Δ) →
  S.SubFit T U σ → MapImage T U σ
quoteMap G.root σ _ = fitted noArgs (λ i v → vacant v i) tt
  where
  vacant : ∀ {a} (v : L.Var L.∅ a) → terms noArgs v ≡ σ v
  vacant ()
quoteMap (G.snoc T A) {U} σ h with
  quoteMap T {U} (λ v → σ (L.vs v)) (λ v → S.retag (A.sub-ren L.wk σ (G.lookup T v)) (h (L.vs v)))
  | Q.quoteE (S.retag (A.sub-ren L.wk σ A) (h L.vz))
... | fitted m p w | Q.authored e q r d = fitted (entry m e) path
  (w , d , A.eq-path (r ∙ (λ i → G.subTy (p (~ i)) A)))
  where
  path : Path (L.Sub _ _) (terms (entry m e)) σ
  path i L.vz = q i
  path i (L.vs v) = p i v

record Shipment : Type where
  constructor ship
  field
    source : P.Program
    target-spine : L.Ctx
    target : P.ScopeCode target-spine
    arguments : Args target-spine (P.spine source)
open Shipment public

Accepted : Shipment → Type
Accepted (ship p _ u m) = P.Admitted p × P.Well u ×
  Paid (P.scope (P.declarations p)) (P.scope u) m

receive : (s : Shipment) → Dec (Accepted s)
receive (ship p _ u m) with P.admit p
... | no bad = no (λ h → bad (fst h))
... | yes source-ok with P.checkScope u
...   | no bad = no (λ h → bad (fst (snd h)))
...   | yes target-ok with check (P.scope (P.declarations p)) (P.valid u target-ok) m
...     | no bad = no (λ h → bad (snd (snd h)))
...     | yes map-ok = yes (source-ok , target-ok , map-ok)

-- The receiver reconstructs both endpoint telescopes and the complete
-- typed substitution. A different arity spine requires no ambient map.
install : (s : Shipment) → Accepted s →
  G.Has (P.scope (target s)) (G.subTy (terms (arguments s)) (P.result (source s)))
    (L.substT (terms (arguments s)) (N.term (P.body (source s))))
install (ship p _ u m) (h , w , d) = P.install p h
  (formMap m (P.valid (P.declarations p) (fst h)) (P.valid u w) d)
