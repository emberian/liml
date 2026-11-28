{-# OPTIONS --cubical --safe --guardedness #-}
module ClockExtensionExamples where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp×; isOfHLevelRetractFromIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Fin using (Fin; fzero; fone; fsuc; fsplit; ¬Fin0; discreteFin; toℕ-injective)
open import Cubical.Data.Fin.Literals
open import Cubical.Data.Nat.Literals
open import Cubical.Data.Fin.Arithmetic using (_+ₘ_)
open import Cubical.Data.Bool using (Bool; true; false; not; _≟_; isSetBool; True; toWitness; toWitnessFalse)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡)

-- The library uses true for the unit of C₂ and false for its generator.
C₂ C₄ C₆ Square : Group₀
C₂ = BoolGroup
C₄ = ℤGroup/ 4
C₆ = ℤGroup/ 6
Square = DirProd C₂ C₂

private
  -- Fin n is the bounded subtype of ℕ. This finite universal decision
  -- procedure delivers the dependent proof at an arbitrary bounded input.
  allFin? : ∀ {n} {P : Fin n → Type} → ((x : Fin n) → Dec (P x)) → Dec ((x : Fin n) → P x)
  allFin? {zero} dec = yes (λ x → Empty.rec (¬Fin0 x))
  allFin? {suc n} {P} dec with dec fzero | allFin? {n} (λ x → dec (fsuc x))
  ... | no bad | _ = no (λ all → bad (all fzero))
  ... | yes _ | no bad = no (λ all → bad (λ x → all (fsuc x)))
  ... | yes at-zero | yes later = yes at where
    at : (x : _) → P x
    at x with fsplit x
    ... | inl p = subst P p at-zero
    ... | inr (k , p) = subst P p (later k)

  implies? : {A B : Type} → Dec A → Dec B → Dec (A → B)
  implies? (no na) _ = yes (λ a → Empty.rec (na a))
  implies? (yes _) (yes b) = yes (λ _ → b)
  implies? (yes a) (no nb) = no (λ f → nb (f a))

  checked : {P : Type} (d : Dec P) → True d → P
  checked d = toWitness {Q = d}

  even : ℕ → Bool
  even zero = true
  even (suc x) = not (even x)

  parity : ∀ {n} → Fin n → Bool
  parity x = even (x .fst)

  parity-law? : (n : ℕ) →
    Dec ((x y : Fin (suc n)) → parity (x +ₘ y) ≡ GroupStr._·_ (C₂ .snd) (parity x) (parity y))
  parity-law? n = allFin? λ x → allFin? λ y →
    parity (x +ₘ y) ≟ GroupStr._·_ (C₂ .snd) (parity x) (parity y)

q₄ : GroupHom C₄ C₂
q₄ = parity , makeIsGroupHom (checked (parity-law? 3) tt)

q₆ : GroupHom C₆ C₂
q₆ = parity , makeIsGroupHom (checked (parity-law? 5) tt)

q× : GroupHom Square C₂
q× = fst , makeIsGroupHom (λ _ _ → refl)

-- Every base value has a representative, even for the quotient that
-- has no coherent section. This evidence is stronger than truncated
-- surjectivity and exhibits the choice that fails on the two-tick law.
parity-cover : (n : ℕ) (b : Bool) → Σ[ x ∈ Fin (suc (suc n)) ] (parity x ≡ b)
parity-cover n true = fzero , refl
parity-cover n false = fone , refl

c₄-cover : (b : Bool) → Σ[ x ∈ C₄ .fst ] (q₄ .fst x ≡ b)
c₄-cover = parity-cover 2

c₆-cover : (b : Bool) → Σ[ x ∈ C₆ .fst ] (q₆ .fst x ≡ b)
c₆-cover = parity-cover 4

Sections : ∀ {E : Group₀} → GroupHom E C₂ → Type
Sections {E} q = Σ[ h ∈ GroupHom C₂ E ] ((b : Bool) → q .fst (h .fst b) ≡ b)

module _ {E : Group₀} (q : GroupHom E C₂) where
  private module G = GroupStr (E .snd)

  generator : Sections q → E .fst
  generator s = s .fst .fst false

  generator-odd : (s : Sections q) → q .fst (generator s) ≡ false
  generator-odd s = s .snd false

  generator-squares-to-unit : (s : Sections q) → generator s G.· generator s ≡ G.1g
  generator-squares-to-unit (h , sec) =
    sym (IsGroupHom.pres· (h .snd) false false) ∙ IsGroupHom.pres1 (h .snd)

  section-from : (x : E .fst) → q .fst x ≡ false → x G.· x ≡ G.1g → Sections q
  section-from x projects square = (h , makeIsGroupHom mult) , right where
    h : Bool → E .fst
    h true = G.1g
    h false = x
    mult : (a b : Bool) → h (GroupStr._·_ (C₂ .snd) a b) ≡ h a G.· h b
    mult true b = sym (G.·IdL (h b))
    mult false true = sym (G.·IdR x)
    mult false false = sym square
    right : (b : Bool) → q .fst (h b) ≡ b
    right true = IsGroupHom.pres1 (q .snd)
    right false = projects

  section-ext : (s t : Sections q) → generator s ≡ generator t → s ≡ t
  section-ext s t path = Σ≡Prop (λ h → isPropΠ λ b → isSetBool _ b)
    (GroupHom≡ (funExt λ { false → path
                         ; true → IsGroupHom.pres1 (s .fst .snd) ∙ sym (IsGroupHom.pres1 (t .fst .snd)) }))

-- A pointed loop over the base generator has a chosen representative
-- and the relation witnessing the square. Both path obligations lie in
-- sets; projection to the representative loses no further choices.
TorsionLift : ∀ {E : Group₀} → GroupHom E C₂ → Type
TorsionLift {E} q = Σ[ x ∈ E .fst ]
  ((GroupStr._·_ (E .snd) x x ≡ GroupStr.1g (E .snd)) × (q .fst x ≡ false))

sections≅torsion : ∀ {E : Group₀} (q : GroupHom E C₂) → Iso (Sections q) (TorsionLift q)
Iso.fun (sections≅torsion q) s = generator q s , generator-squares-to-unit q s , generator-odd q s
Iso.inv (sections≅torsion q) (x , square , odd) = section-from q x odd square
Iso.rightInv (sections≅torsion {E} q) (x , square , odd) =
  Σ≡Prop (λ y → isProp× (GroupStr.is-set (E .snd) _ _) (isSetBool _ _)) refl
Iso.leftInv (sections≅torsion q) s = section-ext q _ s refl

-- Both admissible representatives of the base generator in C₄ leave a
-- residue of two when the base clock's two-tick relation is replayed.
c₄-odd-double : (x : Fin 4) → q₄ .fst x ≡ false → x +ₘ x ≡ 2
c₄-odd-double = checked (allFin? λ x → implies? (parity x ≟ false) (discreteFin (x +ₘ x) 2)) tt

c₄-no-section : ¬ Sections q₄
c₄-no-section s = toWitnessFalse {Q = discreteFin {4} 2 0} tt
  (sym (c₄-odd-double (generator q₄ s) (generator-odd q₄ s)) ∙ generator-squares-to-unit q₄ s)

-- Projecting a pair preserves the generator in its first component. The
-- hidden second component can be either element and determines the lift.
square-section : Bool → Sections q×
square-section b = section-from q× (false , b) refl (λ i → true , self b i) where
  self : (b : Bool) → GroupStr._·_ (C₂ .snd) b b ≡ true
  self false = refl
  self true = refl

square-sections : Iso (Sections q×) Bool
Iso.fun square-sections s = generator q× s .snd
Iso.inv square-sections = square-section
Iso.rightInv square-sections _ = refl
Iso.leftInv square-sections s = section-ext q× _ s λ i →
  generator-odd q× s (~ i) , generator q× s .snd

-- In C₆, residue 1 projects correctly but its double is 2. Residue 3
-- retains the same base generator and has order two. Exhaustion gives
-- uniqueness even when the section was supplied as an arbitrary morphism.
c₆-naive-projects : q₆ .fst 1 ≡ false
c₆-naive-projects = refl

c₆-naive-fails : ¬ Path (Fin 6) (1 +ₘ 1) 0
c₆-naive-fails = toWitnessFalse {Q = discreteFin {6} (1 +ₘ 1) 0} tt

c₆-generator-unique : (x : Fin 6) → q₆ .fst x ≡ false → x +ₘ x ≡ 0 → x ≡ 3
c₆-generator-unique = checked (allFin? λ x → implies? (parity x ≟ false)
  (implies? (discreteFin (x +ₘ x) 0) (discreteFin x 3))) tt

c₆-section : Sections q₆
c₆-section = section-from q₆ 3 refl (toℕ-injective refl)

c₆-unique-section : isContr (Sections q₆)
c₆-unique-section = c₆-section , λ s → section-ext q₆ c₆-section s
  (sym (c₆-generator-unique (generator q₆ s) (generator-odd q₆ s) (generator-squares-to-unit q₆ s)))

c₄-no-torsion-lift : ¬ TorsionLift q₄
c₄-no-torsion-lift t = c₄-no-section (Iso.inv (sections≅torsion q₄) t)

square-torsion-lifts : Iso (TorsionLift q×) Bool
square-torsion-lifts = compIso (invIso (sections≅torsion q×)) square-sections

c₆-unique-torsion-lift : isContr (TorsionLift q₆)
c₆-unique-torsion-lift = isOfHLevelRetractFromIso 0 (invIso (sections≅torsion q₆)) c₆-unique-section
