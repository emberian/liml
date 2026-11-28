{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeChartExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod; invEq; invEquiv; secEq; retEq; equivEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; cong-∙)
open import Cubical.Foundations.Path using (PathPIsoPath; compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Univalence using (univalence)
open import Cubical.Data.Sigma.Properties using (ΣPath≃PathΣ; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sum.Properties using (module ⊎Path; ⊎-equiv)

private variable
  ℓ ℓ′ ℓ″ ℓ‴ : Level
  A : Type ℓ
  B : Type ℓ′
  C : Type ℓ″
  D : Type ℓ‴

-- A chronoport can identify, add, or otherwise reindex old inputs and
-- old labels. A fresh full chart earns its authority by exhibiting the
-- square with each observation previously made.
Along : {A : Type ℓ} {B : Type ℓ′} {X : Type ℓ″} {Y : Type ℓ‴} →
  (old : A ≃ B) → (A → X) → (B → Y) → Type _
Along {A = A} {X = X} {Y} old inputs labels =
  Σ[ whole ∈ (X ≃ Y) ] ((a : A) → whole .fst (inputs a) ≡ labels (old .fst a))

-- The entire repair space is the path space between two new types
-- marked by old inputs. This detects higher identifications introduced
-- at the seam, as well as added points.
module Relative {A : Type ℓ} {B : Type ℓ′} {X Y : Type ℓ″}
                (old : A ≃ B) (inputs : A → X) (labels : B → Y) where
  Marked = Σ[ Z ∈ Type ℓ″ ] (A → Z)
  output : A → Y
  output a = labels (old .fst a)

  label-path : Path Marked (X , inputs) (Y , output) ≃ Along old inputs labels
  label-path = invEquiv ΣPath≃PathΣ ∙ₑ Σ-cong-equiv-snd (λ (p : X ≡ Y) →
    isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)) ∙ₑ
      equivΠCod (λ a → isoToEquiv (PathPIsoPath (λ i → p i) (inputs a) (output a))))
    ∙ₑ Σ-cong-equiv-fst {B = λ whole → (a : A) → whole .fst (inputs a) ≡ output a} univalence

  old-identifications : Along old inputs labels → (a b : A) →
    (inputs a ≡ inputs b) ≃ (output a ≡ output b)
  old-identifications (whole , saved) a b = congEquiv whole
    ∙ₑ compPathlEquiv (sym (saved a)) ∙ₑ compPathrEquiv (saved b)

-- A saved chart can cross successive reindexings. Keep the most recent
-- chart and compose its two paths of agreement. Associativity below is
-- equality of the entire repair record rather than just its final map.
module Composition {u v} where
  private variable
    X X′ X″ X‴ : Type u
    Y Y′ Y″ Y‴ : Type v

  idle : (old : X ≃ Y) → Along old (λ x → x) (λ y → y)
  idle old = old , λ _ → refl

  chain : {old : X ≃ Y} {i₁ : X → X′} {j₁ : Y → Y′} →
    (i₂ : X′ → X″) (j₂ : Y′ → Y″) (r : Along old i₁ j₁) →
    Along (r .fst) i₂ j₂ → Along old (λ x → i₂ (i₁ x)) (λ y → j₂ (j₁ y))
  chain _ j₂ (middle , first) (last , second) = last , λ x → second _ ∙ cong j₂ (first x)

  unit-left : {old : X ≃ Y} (i₁ : X → X′) (j₁ : Y → Y′) (r : Along old i₁ j₁) →
    chain {old = old} {i₁ = λ x → x} {j₁ = λ y → y} i₁ j₁ (idle old) r ≡ r
  unit-left i₁ j₁ (c , valid) s = c , λ x → rUnit (valid x) (~ s)

  unit-right : {old : X ≃ Y} {i₁ : X → X′} {j₁ : Y → Y′} (r : Along old i₁ j₁) →
    chain {old = old} {i₁} {j₁} (λ x → x) (λ y → y) r (idle (r .fst)) ≡ r
  unit-right (c , valid) s = c , λ x → lUnit (valid x) (~ s)

  associate : {old : X ≃ Y} {i₁ : X → X′} {j₁ : Y → Y′}
    (i₂ : X′ → X″) (j₂ : Y′ → Y″) (i₃ : X″ → X‴) (j₃ : Y″ → Y‴)
    (r : Along old i₁ j₁) (s : Along (r .fst) i₂ j₂) (t : Along (s .fst) i₃ j₃) →
    chain {old = old} {λ x → i₂ (i₁ x)} {λ y → j₂ (j₁ y)} i₃ j₃
      (chain {old = old} {i₁} {j₁} i₂ j₂ r s) t ≡
    chain {old = old} {i₁} {j₁} (λ x → i₃ (i₂ x)) (λ y → j₃ (j₂ y)) r
      (chain {old = r .fst} {i₂} {j₂} i₃ j₃ s t)
  associate {i₁ = i₁} i₂ j₂ i₃ j₃ (c , first) (d , second) (e , third) s =
    e , λ x → (cong (third (i₂ (i₁ x)) ∙_) (cong-∙ j₃ (second (i₁ x)) (cong j₂ (first x)))
               ∙ assoc (third (i₂ (i₁ x))) (cong j₃ (second (i₁ x))) (cong j₃ (cong j₂ (first x)))) s

-- For split growth compare the new cases and fresh labels explicitly.
Extension : (A ≃ B) → (C : Type ℓ″) → (D : Type ℓ‴) → Type _
Extension old C D = Along old (inl {B = C}) (inl {B = D})

install : (old : A ≃ B) → C ≃ D → Extension old C D
install old extra = ⊎-equiv old extra , λ _ → refl

private
  -- A value in the tagged right summand is constructively recoverable
  -- once membership of that value in the old summand has been ruled out.
  pick : (z : B ⊎ D) → ((b : B) → z ≡ inl b → ⊥) → Σ[ d ∈ D ] inr d ≡ z
  pick (inl b) not-old = rec (not-old b refl)
  pick (inr d) _ = d , refl

  right : (old : A ≃ B) (e : Extension old C D) →
    (n : C) → Σ[ d ∈ D ] inr d ≡ e .fst .fst (inr n)
  right old (whole , saved) n = pick (whole .fst (inr n)) (λ b eq →
    lower (⊎Path.encode (inr n) (inl (invEq old b))
      (invEq (congEquiv whole) (eq ∙ sym (saved (invEq old b) ∙ cong inl (secEq old b))))))

  inverse : (old : A ≃ B) → Extension old C D → Extension (invEquiv old) D C
  inverse old (whole , saved) = invEquiv whole , λ b →
    cong (invEq whole) (sym (cong inl (secEq old b)) ∙ sym (saved (invEq old b))) ∙
    retEq whole (inl (invEq old b))

  same-right : {n n′ : C} → Path (A ⊎ C) (inr n) (inr n′) → n ≡ n′
  same-right {n = n} {n′} p = lower (⊎Path.encode (inr n) (inr n′) p)

recover : (old : A ≃ B) → Extension old C D → C ≃ D
recover old e@(whole , _) = isoToEquiv (iso forward backward onto back)
  where
  target = right old e
  source = right (invEquiv old) (inverse old e)
  forward = λ n → fst (target n)
  backward = λ d → fst (source d)
  onto = λ d → same-right
    (snd (target (backward d)) ∙ cong (whole .fst) (snd (source d)) ∙ secEq whole (inr d))
  back = λ n → same-right
    (snd (source (forward n)) ∙ cong (invEq whole) (snd (target n)) ∙ retEq whole (inr n))

fresh-address : (old : A ≃ B) (e : Extension old C D) → (n : C) →
  e .fst .fst (inr n) ≡ inr (recover old e .fst n)
fresh-address old e n = sym (snd (right old e n))

-- The equivalence compares whole packages, including specified higher
-- paths in the old agreement. This agreement shortens to its own
-- endpoint along the return path and retains its full proof data.
exact : (old : A ≃ B) → Extension old C D ≃ (C ≃ D)
exact {C = C} {D = D} old = isoToEquiv (iso (recover old) (install old) (λ _ → equivEq refl) restore)
  where
  restore : (e : Extension old C D) → install old (recover old e) ≡ e
  restore e@(whole , saved) i = equivEq {e = ⊎-equiv old (recover old e)} {f = whole}
    (funExt parts) i , λ a j → saved a (~ i ∨ j)
    where
    parts : (v : _ ⊎ C) → ⊎-equiv old (recover old e) .fst v ≡ whole .fst v
    parts (inl a) = sym (saved a)
    parts (inr n) = snd (right old e n)

-- With no new labels, even one additional input rules out preserving
-- the old full chart. An ordinary noninjective query may reuse a label.
no-spare-label : (old : A ≃ B) → Extension old C ⊥ → C → ⊥
no-spare-label old chart = recover old chart .fst
