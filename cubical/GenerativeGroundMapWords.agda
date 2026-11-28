{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundMapWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; length; map)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂; ¬cons≡nil; ¬nil≡cons)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import PureLambdaDiscrete using (varIndex; varIndex-inj; varDiscrete)
import PureLambdaSyntax as L
import GenerativeGroundMap as M
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeGroundSelectors as Q
import GenerativeWire as Wire

private variable
  Γ Δ : L.Ctx

-- One target index per source declaration, newest first. The table is
-- independent of the physical values at both cuts.
prefix-key : {s : O.Layout Γ} {u : O.Layout Δ} → M.Map (O.key s) u → M.Map s u
prefix-key f = M.mapping (λ v → M.keys f (L.vs v)) (λ v → M.tickets f (L.vs v)) (λ v → M.owns f (L.vs v))

prefix-ticket : {s : O.Layout Γ} {k : L.Var Γ L.key} {u : O.Layout Δ} → M.Map (O.ticket s k) u → M.Map s u
prefix-ticket f = M.mapping (λ v → M.keys f (L.vs v)) (λ v → M.tickets f (L.vs v)) (λ v → M.owns f (L.vs v))

encode : (s : O.Layout Γ) {u : O.Layout Δ} → M.Map s u → List ℕ
encode O.root f = []
encode (O.key s) f = varIndex (M.keys f L.vz) ∷ encode s (prefix-key f)
encode (O.ticket s k) f = varIndex (M.tickets f L.vz) ∷ encode s (prefix-ticket f)

width : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) → length (encode s f) ≡ Store.width s
width O.root f = refl
width (O.key s) f = cong suc (width s (prefix-key f))
width (O.ticket s k) f = cong suc (width s (prefix-ticket f))

lookup : List ℕ → ℕ → Maybe ℕ
lookup [] _ = nothing
lookup (n ∷ ns) zero = just n
lookup (_ ∷ ns) (suc i) = lookup ns i

at-key : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) (v : L.Var Γ L.key) →
  lookup (encode s f) (varIndex v) ≡ just (varIndex (M.keys f v))
at-key (O.key s) f L.vz = refl
at-key (O.key s) f (L.vs v) = at-key s (prefix-key f) v
at-key (O.ticket s k) f (L.vs v) = at-key s (prefix-ticket f) v

at-ticket : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) (v : L.Var Γ L.ticket) →
  lookup (encode s f) (varIndex v) ≡ just (varIndex (M.tickets f v))
at-ticket (O.key s) f (L.vs v) = at-ticket s (prefix-key f) v
at-ticket (O.ticket s k) f L.vz = refl
at-ticket (O.ticket s k) f (L.vs v) = at-ticket s (prefix-ticket f) v

unique : (s : O.Layout Γ) {u : O.Layout Δ} (f g : M.Map s u) → encode s f ≡ encode s g → f ≡ g
unique s f g eq = M.map-path
  (λ v → varIndex-inj (just-inj _ _ (sym (at-key s f v) ∙ cong (λ ns → lookup ns (varIndex v)) eq ∙ at-key s g v)))
  (λ v → varIndex-inj (just-inj _ _ (sym (at-ticket s f v) ∙ cong (λ ns → lookup ns (varIndex v)) eq ∙ at-ticket s g v)))

private
  add-key : {s : O.Layout Γ} {u : O.Layout Δ} → M.Map s u → L.Var Δ L.key → M.Map (O.key s) u
  M.keys (add-key f k) L.vz = k
  M.keys (add-key f k) (L.vs v) = M.keys f v
  M.tickets (add-key f k) (L.vs v) = M.tickets f v
  M.owns (add-key f k) (L.vs v) = M.owns f v

  add-ticket : {s : O.Layout Γ} {u : O.Layout Δ} (f : M.Map s u)
    (k : L.Var Γ L.key) (t : L.Var Δ L.ticket) → O.owner u t ≡ M.keys f k → M.Map (O.ticket s k) u
  M.keys (add-ticket f k t p) (L.vs v) = M.keys f v
  M.tickets (add-ticket f k t p) L.vz = t
  M.tickets (add-ticket f k t p) (L.vs v) = M.tickets f v
  M.owns (add-ticket f k t p) L.vz = p
  M.owns (add-ticket f k t p) (L.vs v) = M.owns f v

  checked-index : (Δ : L.Ctx) (a : L.Ty) (i : ℕ) → Dec (Σ[ v ∈ L.Var Δ a ] (varIndex v ≡ i))
  checked-index Δ a = Wire.Decoder.decoding varIndex (Wire.lookupW Δ a) Wire.lookup-round

Candidate : (s : O.Layout Γ) (u : O.Layout Δ) → List ℕ → Type
Candidate s u ns = Σ[ f ∈ M.Map s u ] (encode s f ≡ ns)

-- Includes arity/length and the owner of *every* ticket. Failure refutes
-- the existence of any type-correct map with exactly this serialization.
check : (s : O.Layout Γ) (u : O.Layout Δ) (ns : List ℕ) → Dec (Candidate s u ns)
check O.root u [] = yes (M.mapping (λ ()) (λ ()) (λ ()) , refl)
check O.root u (n ∷ ns) = no (λ z → ¬nil≡cons (snd z))
check (O.key s) u [] = no (λ z → ¬cons≡nil (snd z))
check (O.ticket s k) u [] = no (λ z → ¬cons≡nil (snd z))
check {Δ = Δ} (O.key s) u (i ∷ ns) with check s u ns | checked-index Δ L.key i
... | no bad | _ = no (λ { (f , p) → bad (prefix-key f , cons-inj₂ p) })
... | yes _ | no bad = no (λ { (f , p) → bad (M.keys f L.vz , cons-inj₁ p) })
... | yes (f , es) | yes (k , ei) = yes (add-key f k , cong₂ _∷_ ei es)
check {Δ = Δ} (O.ticket s k) u (i ∷ ns) with check s u ns | checked-index Δ L.ticket i
... | no bad | _ = no (λ { (f , p) → bad (prefix-ticket f , cons-inj₂ p) })
... | yes _ | no bad = no (λ { (f , p) → bad (M.tickets f L.vz , cons-inj₁ p) })
... | yes (f , es) | yes (t , ei) with varDiscrete (O.owner u t) (M.keys f k)
...   | yes p = yes (add-ticket f k t p , cong₂ _∷_ ei es)
...   | no bad = no (λ { (g , p) → bad
       (cong (O.owner u) (varIndex-inj (ei ∙ sym (cons-inj₁ p))) ∙ M.owns g L.vz
        ∙ cong (λ h → M.keys h k) (unique s (prefix-ticket g) f (cons-inj₂ p ∙ sym es))) })

-- The independently arrived ticket at address zero is a true binder;
-- positive selectors are inherited from the table below that binder.
lift-lookup : List ℕ → ℕ → Maybe ℕ
lift-lookup ns zero = just 0
lift-lookup ns (suc i) = map-Maybe suc (lookup ns i)

four : Maybe ℕ → Maybe ℕ → Maybe ℕ → Maybe ℕ → Maybe (List ℕ)
four (just k) (just p) (just d) (just c) = just (k ∷ p ∷ d ∷ c ∷ [])
four _ _ _ _ = nothing

operands : List ℕ → List ℕ → Maybe (List ℕ)
operands ns (k ∷ p ∷ d ∷ c ∷ []) = four (lookup ns k) (lookup ns p) (lift-lookup ns d) (lift-lookup ns c)
operands _ _ = nothing

private
  under-key : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) (v : L.Var (Γ L.▻ L.ticket) L.key) →
    lift-lookup (encode s f) (varIndex v) ≡ just (varIndex (M.under-keys f v))
  under-key s f (L.vs v) = cong (map-Maybe suc) (at-key s f v)

  under-ticket : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) (v : L.Var (Γ L.▻ L.ticket) L.ticket) →
    lift-lookup (encode s f) (varIndex v) ≡ just (varIndex (M.under-tickets f v))
  under-ticket s f L.vz = refl
  under-ticket s f (L.vs v) = cong (map-Maybe suc) (at-ticket s f v)

remaps : (s : O.Layout Γ) {u : O.Layout Δ} (f : M.Map s u) (r : Q.Slots Γ) →
  operands (encode s f) (Q.words r) ≡ just (Q.words (M.move-slots f r))
remaps s f (Q.slots k p d c) i =
  four (at-key s f k i) (at-ticket s f p i) (under-key s f d i) (under-ticket s f c i)
