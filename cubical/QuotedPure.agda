{-# OPTIONS --cubical --safe --guardedness #-}
module QuotedPure where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (nothing; just)
open import Cubical.Data.Unit.Base using (tt*)
import PurePresentation

-- Quotation of the indexed raw syntax, including contexts, types, terms,
-- and substitutions. A node stores the constructor and all of its
-- recursively quoted premises. The constructor's semantic indices follow
-- the source calculus; no node contains its original syntax derivation.
module Reification {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module P = PurePresentation.Present X F
  module L = P.L
  open L
  open P using (Position; entry; lookup; tabulate)

  data Code (s : Sort) : Type (ℓ-suc ℓ) where
    node : (op : Shape s)
           → ((i : Position (children op)) → Code (entry (children op) i))
           → Code s

  fold : ∀ {m} (R : Sort → Type m)
         → ((s : Sort) (op : Shape s) → ((i : Position (children op)) → R (entry (children op) i)) → R s)
         → (s : Sort) → Code s → R s
  fold R alg s (node op args) =
    alg s op (λ i → fold R alg (entry (children op) i) (args i))

  private
    Quote : P.Motive (ℓ-suc ℓ)
    Quote {s} _ = Code s

    build : P.Step Quote
    build {s} t cs = node (fst (unroll {s} t)) cs

    module Q = P.Rec Quote build

  encode : (s : Sort) → Syntax s → Code s
  encode s = Q.run {s}

  decode : (s : Sort) → Code s → Syntax s
  decode = fold Syntax (λ s op cs → roll {s} (op , tabulate {R = Syntax} (children op) cs))

  private
    slots-η : (ss : List Sort) (xs : Slots Syntax ss)
              → tabulate {R = Syntax} ss (lookup {R = Syntax} ss xs) ≡ xs
    slots-η [] tt* = refl
    slots-η (s ∷ ss) (x , xs) i = x , slots-η ss xs i

    slots-β : (ss : List Sort) (f : (i : Position ss) → Syntax (entry ss i)) (i : Position ss)
              → lookup {R = Syntax} ss (tabulate {R = Syntax} ss f) i ≡ f i
    slots-β (s ∷ ss) f nothing = refl
    slots-β (s ∷ ss) f (just i) = slots-β ss (λ j → f (just j)) i

    DecodeEncode : P.Motive (ℓ-suc ℓ)
    DecodeEncode {s} t = decode s (encode s t) ≡ t

    restore : P.Step DecodeEncode
    restore {s} t ih = cong (decode s) (Q.computation {s} t)
      ∙ cong (λ cs → roll {s} (op , tabulate {R = Syntax} ss cs)) (funExt ih)
      ∙ cong (λ xs → roll {s} (op , xs)) (slots-η ss (snd (unroll {s} t)))
      ∙ roll-unroll {s} t
      where
      op = fst (unroll {s} t)
      ss = children op

    fromLayer : {s : Sort} → Layer Syntax s → Code s
    fromLayer (op , xs) = node op (λ i → encode (entry ss i) (lookup {R = Syntax} ss xs i))
      where ss = children op

  decode-encode : (s : Sort) (t : Syntax s) → decode s (encode s t) ≡ t
  decode-encode s = P.Rec.run DecodeEncode restore {s}

  encode-decode : (s : Sort) (c : Code s) → encode s (decode s c) ≡ c
  encode-decode s (node op args) =
    Q.computation {s} (roll {s} u)
    ∙ cong (fromLayer {s}) (unroll-roll {s} u)
    ∙ cong (node op) (funExt (λ i →
        cong (encode (entry ss i)) (slots-β ss ds i)
        ∙ encode-decode (entry ss i) (args i)))
    where
    ss = children op
    ds = λ i → decode (entry ss i) (args i)
    u : Layer Syntax s
    u = op , tabulate {R = Syntax} ss ds

  syntax≃code : (s : Sort) → Syntax s ≃ Code s
  syntax≃code s = isoToEquiv (iso (encode s) (decode s) (encode-decode s) (decode-encode s))

  explicit-substitution? : {s : Sort} → Code s → Bool
  explicit-substitution? (node node-inst _) = true
  explicit-substitution? _ = false

  -- An equational quotient can expose a canonical representative. Reconstructing
  -- the *particular* constructor history additionally requires raw code as input.
  module ConversionBoundary (G : Type ℓ) where
    open Raw
    sort = tmS G (λ _ → Flag) (λ _ → lift true)

    no-exact-quotation-through-conversion : ∀ {m} {E : Type m}
      (class : Syntax sort → E) → class (inst trueT ident) ≡ class trueT
      → (read-back : E → Code sort)
      → ((t : Syntax sort) → read-back (class t) ≡ encode sort t)
      → ⊥
    no-exact-quotation-through-conversion class id-law read-back exact =
      true≢false (cong (explicit-substitution? {sort})
        (sym (exact (inst trueT ident)) ∙ cong read-back id-law ∙ exact trueT))
