{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationRecovery where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; equivΠCod; isEquiv; equiv-proof; fiber; isPropIsEquiv; idIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; Σ-Π-≃)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Empty.Base using (⊥; rec)

-- A receipt for the same report can have many origins, possibly related
-- by higher paths. Reading a cached value needs the actual reporting path.
module Along {h b p f} {H : Type h} {B : Type b} (q : H → B)
    (Packed : B → Type p) (Fine : H → Type f)
    (decode : (x : H) → Packed (q x) → Fine x) where
  Policy = (r : B) → Packed r
  Local = (x : H) → Fine x

  restrict : Policy → Local
  restrict z x = decode x (z (q x))

  Agreement : Local → (r : B) → Packed r → fiber q r → Type f
  Agreement saved r u (x , line) = decode x (subst Packed (sym line) u) ≡ saved x

  Payment : Local → B → Type _
  Payment saved r = Σ[ u ∈ Packed r ] ((a : fiber q r) → Agreement saved r u a)

  private
    spread : ∀ {v} (K : (x : H) (r : B) → q x ≡ r → Type v) →
      ((x : H) → K x (q x) refl) ≃ ((r : B) → (a : fiber q r) → K (a .fst) r (a .snd))
    spread K = isoToEquiv (iso promote readback right left)
      where
      promote : ((x : H) → K x (q x) refl) → (r : B) → (a : fiber q r) → K (a .fst) r (a .snd)
      promote k r (x , line) = J (K x) (k x) line

      readback : ((r : B) → (a : fiber q r) → K (a .fst) r (a .snd)) → (x : H) → K x (q x) refl
      readback k x = k (q x) (x , refl)

      left : ∀ k → readback (promote k) ≡ k
      left k = funExt λ x → JRefl (K x) (k x)

      right : ∀ k → promote (readback k) ≡ k
      right k = funExt λ r → funExt λ { (x , line) →
        J (λ r l → promote (readback k) r (x , l) ≡ k r (x , l))
          (JRefl (K x) (readback k x)) line }

  exact : (saved : Local) → fiber restrict saved ≃ ((r : B) → Payment saved r)
  exact saved = Σ-cong-equiv-snd (λ policy → invEquiv funExtEquiv
    ∙ₑ equivΠCod (λ x → compPathlEquiv (cong (decode x) (substRefl {B = Packed} (policy (q x)))))
    ∙ₑ spread (λ x r line → Agreement saved r (policy r) (x , line))) ∙ₑ invEquiv Σ-Π-≃

  -- A brand-new report owes its whole packed value; there are no
  -- historical outputs to reproduce. This applies equally to typed code.
  fresh : ∀ saved r → (fiber q r → ⊥) → Payment saved r ≃ Packed r
  fresh saved r empty = isoToEquiv (iso fst
    (λ u → u , λ o → rec (empty o)) (λ _ → refl)
    (λ { (u , agree) → cong (u ,_) (funExt λ o → rec (empty o)) }))

-- Which atomic edits can represent *every* possible source program?
-- Asking to recover the identity of the fine receipt, paired with its
-- reporting path, already probes all higher information in the report.
module Universal {ℓ} {H B : Type ℓ} (q : H → B) where
  pre : ∀ {p} (P : B → Type p) → ((r : B) → P r) → ((x : H) → P (q x))
  pre P z x = z (q x)

  Origin = fiber q
  checkpoint : (x : H) → Origin (q x)
  checkpoint x = x , refl

  Probe = fiber (pre Origin) checkpoint

  reflect : Probe → isEquiv q
  equiv-proof (reflect (center , restores)) r =
    center r , λ { (x , line) → J (λ r l → center r ≡ (x , l)) (funExt⁻ restores x) line }

  -- Precomposition along an equivalence preserves *dependent* sections,
  -- including their paths. The base law is the identity on sections.
  exact-pull : ∀ {p} → isEquiv q → (P : B → Type p) → isEquiv (pre P)
  exact-pull {p} e P = EquivJ
    (λ X a → isEquiv (λ (g : (r : B) → P r) (x : X) → g (a .fst x)))
    (idIsEquiv _) (q , e)

  produce : isEquiv q → Probe
  produce e = equiv-proof (exact-pull e Origin) checkpoint .fst

  probe-is-prop : isProp Probe
  probe-is-prop u v = sym (c .snd u) ∙ c .snd v
    where c = equiv-proof (exact-pull (reflect u) Origin) checkpoint

  probe-complete : Probe ≃ isEquiv q
  probe-complete = isoToEquiv (iso reflect produce (λ e → isPropIsEquiv q _ e)
    (λ u → probe-is-prop _ u))

  All = (P : B → Type ℓ) (saved : (x : H) → P (q x)) → fiber (pre P) saved

  all-complete : All ≃ isEquiv q
  all-complete = isoToEquiv (iso recover realize (λ e → isPropIsEquiv q _ e)
    (λ k → funExt λ P → funExt λ saved →
      equiv-proof (exact-pull (recover k) P) saved .snd (k P saved)))
    where
    recover : All → isEquiv q
    recover k = reflect (k Origin checkpoint)

    realize : isEquiv q → All
    realize e P saved = equiv-proof (exact-pull e P) saved .fst
