{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireScope where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (¬nil≡cons; ¬cons≡nil; cons-inj₁; cons-inj₂)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as P
import GenerativeAnnotatedMap as M
import GenerativeWire as W

private variable
  Γ Δ : L.Ctx

-- Newest field first on the wire. The arity spine is supplied independently:
-- missing, extra, mis-scoped and ill-sorted declarations are all representable.
emitScope : P.ScopeCode Γ → List W.RawForm
emitScope P.rootC = []
emitScope (P.snocC s f) = W.emitF f ∷ emitScope s

decodeScope : (Γ : L.Ctx) (xs : List W.RawForm) →
  Dec (Σ[ s ∈ P.ScopeCode Γ ] emitScope s ≡ xs)
decodeScope L.∅ [] = yes (P.rootC , refl)
decodeScope L.∅ (_ ∷ _) = no (λ { (P.rootC , p) → ¬nil≡cons p })
decodeScope (_ L.▻ _) [] = no (λ { (P.snocC _ _ , p) → ¬cons≡nil p })
decodeScope (Γ L.▻ a) (x ∷ xs) with decodeScope Γ xs | W.decodeF Γ a x
... | no bad | _ = no (λ { (P.snocC s f , p) → bad (s , cons-inj₂ p) })
... | yes _ | no bad = no (λ { (P.snocC s f , p) → bad (f , cons-inj₁ p) })
... | yes (s , p) | yes (f , q) = yes (P.snocC s f , cong₂ _∷_ q p)

uniqueScope : (s t : P.ScopeCode Γ) → emitScope s ≡ emitScope t → s ≡ t
uniqueScope P.rootC P.rootC _ = refl
uniqueScope (P.snocC s f) (P.snocC t g) p = cong₂ P.snocC
  (uniqueScope s t (cons-inj₂ p)) (W.uniqueF {x = f} {y = g} (cons-inj₁ p))

-- The destination scope is shared by all argument terms. The arity
-- spine of the origin determines how many old handles must be paid.
emitArgs : M.Args Δ Γ → List W.RawTerm
emitArgs M.noArgs = []
emitArgs (M.entry m e) = W.emitE e ∷ emitArgs m

decodeArgs : (Γ Δ : L.Ctx) (xs : List W.RawTerm) →
  Dec (Σ[ m ∈ M.Args Δ Γ ] emitArgs m ≡ xs)
decodeArgs L.∅ Δ [] = yes (M.noArgs , refl)
decodeArgs L.∅ Δ (_ ∷ _) = no (λ { (M.noArgs , p) → ¬nil≡cons p })
decodeArgs (_ L.▻ _) Δ [] = no (λ { (M.entry _ _ , p) → ¬cons≡nil p })
decodeArgs (Γ L.▻ a) Δ (x ∷ xs) with decodeArgs Γ Δ xs | W.decodeE Δ a x
... | no bad | _ = no (λ { (M.entry m e , p) → bad (m , cons-inj₂ p) })
... | yes _ | no bad = no (λ { (M.entry m e , p) → bad (e , cons-inj₁ p) })
... | yes (m , p) | yes (e , q) = yes (M.entry m e , cong₂ _∷_ q p)

uniqueArgs : (m n : M.Args Δ Γ) → emitArgs m ≡ emitArgs n → m ≡ n
uniqueArgs M.noArgs M.noArgs _ = refl
uniqueArgs (M.entry m e) (M.entry n f) p = cong₂ M.entry
  (uniqueArgs m n (cons-inj₂ p)) (W.uniqueE {x = e} {y = f} (cons-inj₁ p))

-- A failed check at the unique parse refutes every way of reading this
-- wire at these arities. This leaves certificate and semantic paths open.
checkUnique : ∀ {Tree Code : Type} {emit : Code → Tree} (x : Tree)
  (decode : Dec (Σ[ c ∈ Code ] emit c ≡ x))
  (unique : (c d : Code) → emit c ≡ emit d → c ≡ d)
  (P : Code → Type) (check : (c : Code) → Dec (P c)) →
  Dec (Σ[ c ∈ Code ] (emit c ≡ x) × P c)
checkUnique x (no bad) unique P check = no (λ { (c , p , _) → bad (c , p) })
checkUnique x (yes (c , p)) unique P check with check c
... | yes h = yes (c , p , h)
... | no bad = no (λ { (d , q , h) → bad (subst P (unique d c (q ∙ sym p)) h) })

scopeAt : (Γ : L.Ctx) (xs : List W.RawForm) →
  Dec (Σ[ s ∈ P.ScopeCode Γ ] (emitScope s ≡ xs) × P.Well s)
scopeAt Γ xs = checkUnique xs (decodeScope Γ xs) uniqueScope P.Well P.checkScope
