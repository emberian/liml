{-# OPTIONS --cubical --safe --guardedness #-}
module InternalOperationCode where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥*)
open import Cubical.Data.Bool using (Bool; not; notEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaDenotation as Dn
import PureLambdaCanonical as Canon
import PureLambdaStability as Stable
import ScopedOperation as O

-- A point and a path generator in the code language. Turning the chart
-- changes its orientation witness. The code itself contains no Agda function.
data Chart : Type where
  origin : Chart
  turn : origin ≡ origin

Orientation : Chart → Type
Orientation origin = Bool
Orientation (turn i) = ua notEquiv i

flips : (b : Bool) → subst Orientation turn b ≡ not b
flips = uaβ notEquiv

Terms : (s : Level) → Type (ℓ-suc s)
Terms s = L.Ctx → L.Ty → Type s

data Family {s} (T : Terms s) (Γ : L.Ctx) : L.Ty → Type s where
  name : Family T Γ L.key
  scalar : Family T Γ L.ticket
  reply : T Γ L.key → Family T Γ L.ticket
  pi : ∀ {a b} → Family T Γ a → Family T (Γ L.▻ a) b → Family T Γ (a L.⇒ b)
  sigma : ∀ {a b} → Family T Γ a → Family T (Γ L.▻ a) b → Family T Γ (a L.⊗ b)

-- E is the selected first-order vocabulary of primitive law instructions.
-- Its interpreter lives in Basis. Rows or functions supplied by the host
-- are never stored as children of the constructors of the core language.
data Law {s} (T : Terms s) (E : L.Ctx → Type) (Γ : L.Ctx) : Type s where
  allow deny : Law T E Γ
  ground : T Γ L.key → T Γ L.ticket → Law T E Γ
  equal : ∀ {a} → T Γ a → T Γ a → Law T E Γ
  follows : ℕ → Law T E Γ
  badge : Chart → Law T E Γ
  both either : Law T E Γ → Law T E Γ → Law T E Γ
  foreign : E Γ → Law T E Γ

-- Call world, argument, reply and reached cut are distinct successive
-- binders. All fields are syntax under a fixed finite telescope.
record Shape {s} (T : Terms s) (E : L.Ctx → Type) (Γ : L.Ctx) : Type s where
  constructor fields
  field
    {input output} : L.Ty
    argument : Family T (Γ L.▻ L.key) input
    response : Family T (Γ L.▻ L.key L.▻ input) output
    successor : T (Γ L.▻ L.key L.▻ input L.▻ output) L.key
    contract : Law T E (Γ L.▻ L.key L.▻ input L.▻ output L.▻ L.key)

desc : ∀ {s} {T : Terms s} {E Γ a b} → Family T (Γ L.▻ L.key) a →
  Family T (Γ L.▻ L.key L.▻ a) b → T (Γ L.▻ L.key L.▻ a L.▻ b) L.key →
  Law T E (Γ L.▻ L.key L.▻ a L.▻ b L.▻ L.key) → Shape T E Γ
desc = fields

OpCode NormalCode Presented : (L.Ctx → Type) → L.Ctx → Type
OpCode = Shape L.Term
NormalCode = Shape L.Nf
Presented = Shape Canon.Presented

record Basis {ℓ} (W Ticket : Type ℓ) (E : L.Ctx → Type) : Type (ℓ-suc ℓ) where
  private module D = Dn.Model W Ticket
  field
    Answers : W → Ticket → Type ℓ
    Trace : ℕ → W → W → Type ℓ
    route : ∀ n x y → Trace n x y → x ≡ y
    read-law : ∀ {Γ} → E Γ → D.Env Γ → (x y : W) → x ≡ y → Type ℓ

module Decode {ℓ} (W Ticket : Type ℓ) {E : L.Ctx → Type} (basis : Basis W Ticket E) where
  module D = Dn.Model W Ticket
  private module B = Basis basis

  module With {s} {T : Terms s} (eval : ∀ {Γ a} → T Γ a → D.Env Γ → D.Val a) where
    family : ∀ {Γ a} → Family T Γ a → D.Env Γ → D.Val a → Type ℓ
    family name δ x = Unit*
    family scalar δ x = Unit*
    family (reply k) δ r = B.Answers (eval k δ) r
    family (pi A C) δ f = (x : D.Val _) → family A δ x → family C (D.extend δ x) (f x)
    family (sigma A C) δ v = family A δ (fst v) × family C (D.extend δ (fst v)) (snd v)

    law : ∀ {Γ} → Law T E Γ → D.Env Γ → (x y : W) → x ≡ y → Type ℓ
    law allow δ x y p = Unit*
    law deny δ x y p = ⊥*
    law (ground k t) δ x y p = B.Answers (eval k δ) (eval t δ)
    law (equal l r) δ x y p = eval l δ ≡ eval r δ
    law (follows n) δ x y p = Σ (B.Trace n x y) λ h → B.route n x y h ≡ p
    law (badge c) δ x y p = Lift (Orientation c)
    law (both f g) δ x y p = law f δ x y p × law g δ x y p
    law (either f g) δ x y p = law f δ x y p ⊎ law g δ x y p
    law (foreign e) δ x y p = B.read-law e δ x y p

    operation : ∀ {Γ} → Shape T E Γ → D.Env Γ → O.Operation W
    operation c δ = record
      { Arg = λ w → Σ (D.Val C.input) (family C.argument (D.extend δ w))
      ; Reply = λ w (x , _) → Σ (D.Val C.output) (family C.response (D.extend (D.extend δ w) x))
      ; next = λ w (x , _) (r , _) → eval C.successor (D.extend (D.extend (D.extend δ w) x) r)
      ; Law = λ w (x , _) (r , _) z p →
          let here = D.extend (D.extend (D.extend δ w) x) r
          in law C.contract (D.extend here z) (eval C.successor here) z p }
      where module C = Shape c

  open With {T = L.Term} D.eval public
