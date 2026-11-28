{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredReceiptReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not) renaming (_≟_ to bit?)
open import Cubical.Data.Bool.Properties using (not≢const; isSetBool)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (discreteMaybe; just-inj)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
import PureLambdaSyntax as L
import InternalOperationCode as C
import InternalOperationResident as Resident
import AuthoredResidentSyntax as F

private module Ex = Resident.Example
open Ex using (module M)

Observation = List Bool

words? : Discrete Observation
words? = discreteList bit?

read? : Discrete (Maybe Observation)
read? = discreteMaybe words?

words : F.Mode → (k call a ticket z : Bool) → Observation
words F.scalar k call a t z = false ∷ k ∷ call ∷ a ∷ t ∷ z ∷ []
words F.packet k call a t z = true ∷ k ∷ call ∷ a ∷ a ∷ t ∷ z ∷ []

-- Inspect argument and response constructors before projecting their actual
-- values. A packet may carry a reply key different from its input. Its key
-- and public ticket are read independently. The endpoint path and law stay
-- in the receipt; neither is needed to decide this public observation.
read : ∀ {z} → M.Receipt z → Maybe Observation
read {z} (M.captured (L.∅ L.▻ L.key) (C.fields C.scalar C.scalar _ _) γ , w , a , r , _) =
  just (false ∷ γ L.vz ∷ w ∷ fst a ∷ fst r ∷ z ∷ [])
read {z} (M.captured (L.∅ L.▻ L.key) (C.fields C.name (C.sigma C.name C.scalar) _ _) γ , w , a , r , _) =
  just (true ∷ γ L.vz ∷ w ∷ fst a ∷ fst (fst r) ∷ snd (fst r) ∷ z ∷ [])
read _ = nothing

target : F.Mode → Bool → Bool → Bool
target F.scalar k a = k
target F.packet k a = a

terminal : (s : F.Mode) (k call a t b : Bool) → M.Receipt (target s k a)
terminal F.scalar k w a t b = Ex.captured-key false k , w , (a , tt*) , (t , tt*) , refl , lift b , refl
terminal F.packet k w a t b = Resident.Heterogeneous.packet k , w , (a , tt*) , ((a , t) , tt* , tt*) , refl , refl

read-terminal : (s : F.Mode) (k w a t b : Bool) →
  read (terminal s k w a t b) ≡ just (words s k w a t (target s k a))
read-terminal F.scalar k w a t b = refl
read-terminal F.packet k w a t b = refl

private
  Γ = L.∅ L.▻ L.key

  scalar-code : C.Chart → C.OpCode Ex.E Γ
  scalar-code c = C.fields C.scalar C.scalar (C.Shape.successor (Ex.spec false))
    (C.both (C.badge c) (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz)))))))

  along-chart : (k w a t : Bool) (c : C.Chart) → C.Orientation c → M.Receipt k
  along-chart k w a t c b = M.captured Γ (scalar-code c) (M.D.extend M.empty-environment k) ,
    w , (a , tt*) , (t , tt*) , refl , lift b , refl

-- With the descriptor packaged inside the receipt, its chart can turn. The
-- resulting path changes the Boolean law witness while every word of the
-- public observation remains constant. Reading the badge requires retaining
-- the descriptor as a fixed external index.
scalar-turn : (k w a t b : Bool) → terminal F.scalar k w a t b ≡ terminal F.scalar k w a t (not b)
scalar-turn k w a t b = (λ i → along-chart k w a t (C.turn i) (subst-filler C.Orientation C.turn b i))
  ∙ cong (along-chart k w a t C.origin) (C.flips b)

no-ambient-badge : (k w a t : Bool) (inspect : M.Receipt k → Bool) →
  ((b : Bool) → inspect (terminal F.scalar k w a t b) ≡ b) → ⊥
no-ambient-badge k w a t inspect correct = not≢const false
  (sym (correct true) ∙ sym (cong inspect (scalar-turn k w a t false)) ∙ correct false)

-- Closed producer runs can finish at different indices. Include that
-- actual cut in a receipt before comparing the two complete packages.
ClosedReceipt = Σ Bool M.Receipt

record Terminal : Type where
  constructor delivery
  field
    mode : F.Mode
    key call argument ticket badge : Bool
open Terminal public

pack : Terminal → ClosedReceipt
pack (delivery s k w a t b) = target s k a , terminal s k w a t b

encode : Terminal → Observation
encode (delivery s k w a t b) = words s k w a t (target s k a)

read-pack : (x : Terminal) → read (snd (pack x)) ≡ just (encode x)
read-pack (delivery s k w a t b) = read-terminal s k w a t b

-- Choose the false scalar badge as representative. Turning the public
-- descriptor gives a path to either badge. A packet carries no badge.
private
  canonical-badge : (s : F.Mode) (k w a t b : Bool) →
    pack (delivery s k w a t false) ≡ pack (delivery s k w a t b)
  canonical-badge F.scalar k w a t false = refl
  canonical-badge F.scalar k w a t true i = k , scalar-turn k w a t false i
  canonical-badge F.packet k w a t b = refl

  from-words : Observation → ClosedReceipt
  from-words (false ∷ k ∷ w ∷ a ∷ t ∷ z ∷ []) = pack (delivery F.scalar k w a t false)
  from-words (true ∷ k ∷ w ∷ a ∷ r ∷ t ∷ z ∷ []) = pack (delivery F.packet k w a t false)
  from-words _ = pack (delivery F.scalar false false false false false)

  recover : (x : Terminal) → from-words (encode x) ≡ pack x
  recover (delivery F.scalar k w a t b) = canonical-badge F.scalar k w a t b
  recover (delivery F.packet k w a t b) = refl

reflects : (x y : Terminal) → encode x ≡ encode y → pack x ≡ pack y
reflects x y p = sym (recover x) ∙ cong from-words p ∙ recover y

preserves : (x y : Terminal) → pack x ≡ pack y → encode x ≡ encode y
preserves x y p = just-inj _ _ (sym (read-pack x) ∙ cong (λ r → read (snd r)) p ∙ read-pack y)

-- This decision concerns existence of a path. Distinct paths through the
-- descriptor's chart are still possible, even when the words coincide.
same-return? : (x y : Terminal) → Dec (pack x ≡ pack y)
same-return? x y with words? (encode x) (encode y)
... | yes eq = yes (reflects x y eq)
... | no apart = no (λ p → apart (preserves x y p))

-- Choose a representative at the requested cut. An absent observation or
-- decoded cut mismatch uses the scalar default. The retraction below applies
-- to observations made from terminal deliveries.
private
  at-cut : (z : Bool) → ClosedReceipt → M.Receipt z
  at-cut z (y , r) with bit? y z
  ... | yes p = subst M.Receipt p r
  ... | no _ = terminal F.scalar z false false false false

  same-cut : (z : Bool) (r : M.Receipt z) → at-cut z (z , r) ≡ r
  same-cut z r with bit? z z
  ... | yes p = cong (λ q → subst M.Receipt q r) (isSetBool z z p refl) ∙ substRefl {B = M.Receipt} r
  ... | no apart = Empty.rec (apart refl)

restore : (z : Bool) → Maybe Observation → M.Receipt z
restore z nothing = terminal F.scalar z false false false false
restore z (just ws) = at-cut z (from-words ws)

restore-terminal : (s : F.Mode) (k w a t b : Bool) →
  restore (target s k a) (read (terminal s k w a t b)) ≡ terminal s k w a t b
restore-terminal s k w a t b = cong (restore z) (read-terminal s k w a t b)
  ∙ cong (at-cut z) (recover (delivery s k w a t b)) ∙ same-cut z (terminal s k w a t b)
  where z = target s k a
