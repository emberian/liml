{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredReturnMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
import AuthoredResponseTree as T
import AuthoredResidentBehavior as B
import AuthoredFaithfulReadback as Faithful
import InternalOperationResident as Resident

open Resident.Example using (module P; Wire)

private
  wire? : Discrete Wire
  wire? = discreteΣ _≟_ (λ _ → discreteΣ _≟_ (λ _ → _≟_))

module For {a l} {A : Bool → Type a} {L : Type l}
  (read : (z : Bool) → A z → L)
  (inj : ∀ z {x y} → read z x ≡ read z y → x ≡ y) where

  mapped : ∀ {w} → P.Program A w → P.Program (λ _ → L) w
  mapped p = P.bind p (λ z r → P.ret (read z r))

  private
    module Source = B.Readback read
    module Ground = B.Readback (λ (_ : Bool) (x : L) → x)
    module F = Faithful.For read inj

  -- Mapping a terminal value preserves the command, destination and
  -- continuation selected by each of the four possible primitive answers.
  normal-map : ∀ {w} (p : P.Program A w) → Source.normal p ≡ Ground.normal (mapped p)
  normal-map (P.ret x) = refl
  normal-map (P.call c k) i = T.ask c
    (normal-map (k (false , lift false)) i) (normal-map (k (false , lift true)) i)
    (normal-map (k (true , lift false)) i)  (normal-map (k (true , lift true)) i)

  reflect : ∀ {w} (p q : P.Program A w) → mapped p ≡ mapped q → p ≡ q
  reflect p q h = F.faithful p q (normal-map p ∙ cong Ground.normal h ∙ sym (normal-map q))

  program-discrete : Discrete L → ∀ w → Discrete (P.Program A w)
  program-discrete leaf? w p q with T.distinguish wire? leaf? (Source.normal p) (Source.normal q)
  ... | inl h = yes (F.faithful p q h)
  ... | inr (word , clash) = no (λ h → clash (cong (λ t → T.observe (Source.normal t) word) h))

ground-discrete : ∀ {l} {L : Type l} → Discrete L → ∀ w → Discrete (P.Program (λ _ → L) w)
ground-discrete {L = L} = For.program-discrete (λ (_ : Bool) (x : L) → x) (λ _ h → h)
