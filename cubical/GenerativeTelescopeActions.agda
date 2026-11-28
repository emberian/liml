{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeActions where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import PureLambdaStructure as S
open import GenerativeTelescope using (Ty; name; reply; pi; sigma; renTy; subTy; atTy; wkTy;
  _≅_; eq-name; eq-reply; eq-pi; eq-sigma)

private variable
  Γ Δ Θ : L.Ctx
  a b c : L.Ty

eq-refl : (A : Ty Γ a) → A ≅ A
eq-refl name = eq-name
eq-refl (reply k) = eq-reply L.eq-refl
eq-refl (pi A B) = eq-pi (eq-refl A) (eq-refl B)
eq-refl (sigma A B) = eq-sigma (eq-refl A) (eq-refl B)

eq-path : {A B : Ty Γ a} → A ≡ B → A ≅ B
eq-path {A = A} p = subst (A ≅_) p (eq-refl A)

eq-sym : {A B : Ty Γ a} → A ≅ B → B ≅ A
eq-sym eq-name = eq-name
eq-sym (eq-reply p) = eq-reply (L.eq-sym p)
eq-sym (eq-pi p q) = eq-pi (eq-sym p) (eq-sym q)
eq-sym (eq-sigma p q) = eq-sigma (eq-sym p) (eq-sym q)

eq-trans : {A B C : Ty Γ a} → A ≅ B → B ≅ C → A ≅ C
eq-trans eq-name eq-name = eq-name
eq-trans (eq-reply p) (eq-reply q) = eq-reply (L.eq-trans p q)
eq-trans (eq-pi p q) (eq-pi p′ q′) = eq-pi (eq-trans p p′) (eq-trans q q′)
eq-trans (eq-sigma p q) (eq-sigma p′ q′) = eq-sigma (eq-trans p p′) (eq-trans q q′)

ren-eq : (r : L.Ren Γ Δ) {A B : Ty Γ a} → A ≅ B → renTy r A ≅ renTy r B
ren-eq r eq-name = eq-name
ren-eq r (eq-reply e) = eq-reply (S.rename-eq r e)
ren-eq r (eq-pi p q) = eq-pi (ren-eq r p) (ren-eq (L.liftR r) q)
ren-eq r (eq-sigma p q) = eq-sigma (ren-eq r p) (ren-eq (L.liftR r) q)

sub-eq : (θ : L.Sub Γ Δ) {A B : Ty Γ a} → A ≅ B → subTy θ A ≅ subTy θ B
sub-eq θ eq-name = eq-name
sub-eq θ (eq-reply e) = eq-reply (S.subst-eq θ e)
sub-eq θ (eq-pi p q) = eq-pi (sub-eq θ p) (sub-eq (L.liftS θ) q)
sub-eq θ (eq-sigma p q) = eq-sigma (sub-eq θ p) (sub-eq (L.liftS θ) q)

-- Every occurrence of a key in a dependent code is an actual arity term.
-- Literal paths between simultaneous maps give literal paths of codes.
ren-ext : {r s : L.Ren Γ Δ} → S.RenEq r s → (A : Ty Γ a) → renTy r A ≡ renTy s A
ren-ext h name = refl
ren-ext h (reply k) = cong reply (S.ren-cong h k)
ren-ext h (pi A B) = cong₂ pi (ren-ext h A) (ren-ext (S.lift-ren-eq h) B)
ren-ext h (sigma A B) = cong₂ sigma (ren-ext h A) (ren-ext (S.lift-ren-eq h) B)

sub-ext : {θ τ : L.Sub Γ Δ} → S.SubEq θ τ → (A : Ty Γ a) → subTy θ A ≡ subTy τ A
sub-ext h name = refl
sub-ext h (reply k) = cong reply (S.subst-cong h k)
sub-ext h (pi A B) = cong₂ pi (sub-ext h A) (sub-ext (S.lift-sub-eq h) B)
sub-ext h (sigma A B) = cong₂ sigma (sub-ext h A) (sub-ext (S.lift-sub-eq h) B)

ren-id : (A : Ty Γ a) → renTy L.idR A ≡ A
ren-id name = refl
ren-id (reply k) = cong reply (S.rename-id k)
ren-id (pi A B) = cong₂ pi (ren-id A) (ren-ext S.lift-id B ∙ ren-id B)
ren-id (sigma A B) = cong₂ sigma (ren-id A) (ren-ext S.lift-id B ∙ ren-id B)

sub-id : (A : Ty Γ a) → subTy L.idS A ≡ A
sub-id name = refl
sub-id (reply k) = cong reply (S.subst-id k)
sub-id (pi A B) = cong₂ pi (sub-id A) (sub-ext S.lift-idS B ∙ sub-id B)
sub-id (sigma A B) = cong₂ sigma (sub-id A) (sub-ext S.lift-idS B ∙ sub-id B)

ren-comp : (r : L.Ren Γ Δ) (s : L.Ren Δ Θ) (A : Ty Γ a) →
  renTy s (renTy r A) ≡ renTy (L.thenR r s) A
ren-comp r s name = refl
ren-comp r s (reply k) = cong reply (S.rename-comp r s k)
ren-comp r s (pi A B) = cong₂ pi (ren-comp r s A)
  (ren-comp (L.liftR r) (L.liftR s) B ∙ ren-ext (S.lift-comp r s) B)
ren-comp r s (sigma A B) = cong₂ sigma (ren-comp r s A)
  (ren-comp (L.liftR r) (L.liftR s) B ∙ ren-ext (S.lift-comp r s) B)

ren-sub : (θ : L.Sub Γ Δ) (r : L.Ren Δ Θ) (A : Ty Γ a) →
  renTy r (subTy θ A) ≡ subTy (λ v → L.rename r (θ v)) A
ren-sub θ r name = refl
ren-sub θ r (reply k) = cong reply (S.rename-subst θ r k)
ren-sub θ r (pi A B) = cong₂ pi (ren-sub θ r A)
  (ren-sub (L.liftS θ) (L.liftR r) B ∙ sub-ext (S.lift-ren-sub θ r) B)
ren-sub θ r (sigma A B) = cong₂ sigma (ren-sub θ r A)
  (ren-sub (L.liftS θ) (L.liftR r) B ∙ sub-ext (S.lift-ren-sub θ r) B)

sub-ren : (r : L.Ren Γ Δ) (θ : L.Sub Δ Θ) (A : Ty Γ a) →
  subTy θ (renTy r A) ≡ subTy (λ v → θ (r v)) A
sub-ren r θ name = refl
sub-ren r θ (reply k) = cong reply (S.subst-rename r θ k)
sub-ren r θ (pi A B) = cong₂ pi (sub-ren r θ A)
  (sub-ren (L.liftR r) (L.liftS θ) B ∙ sub-ext (S.lift-sub-ren r θ) B)
sub-ren r θ (sigma A B) = cong₂ sigma (sub-ren r θ A)
  (sub-ren (L.liftR r) (L.liftS θ) B ∙ sub-ext (S.lift-sub-ren r θ) B)

sub-comp : (θ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (A : Ty Γ a) →
  subTy τ (subTy θ A) ≡ subTy (λ v → L.substT τ (θ v)) A
sub-comp θ τ name = refl
sub-comp θ τ (reply k) = cong reply (S.subst-comp θ τ k)
sub-comp θ τ (pi A B) = cong₂ pi (sub-comp θ τ A)
  (sub-comp (L.liftS θ) (L.liftS τ) B ∙ sub-ext (S.lift-sub-comp θ τ) B)
sub-comp θ τ (sigma A B) = cong₂ sigma (sub-comp θ τ A)
  (sub-comp (L.liftS θ) (L.liftS τ) B ∙ sub-ext (S.lift-sub-comp θ τ) B)

ren-wk : (r : L.Ren Γ Δ) (A : Ty Γ a) → renTy (L.liftR {A = b} r) (wkTy A) ≡ wkTy (renTy r A)
ren-wk r A = ren-comp L.wk (L.liftR r) A ∙ sym (ren-comp r L.wk A)

sub-wk : (θ : L.Sub Γ Δ) (A : Ty Γ a) → subTy (L.liftS {A = b} θ) (wkTy A) ≡ wkTy (subTy θ A)
sub-wk θ A = sub-ren L.wk (L.liftS θ) A ∙ sym (ren-sub θ L.wk A)

at-wk : (A : Ty Γ a) (x : L.Term Γ b) → atTy (wkTy A) x ≡ A
at-wk A x = sub-ren L.wk (L.single x) A ∙ sub-id A

-- On entering the same binder again for eta expansion, its fresh argument
-- restores the original index, including references to the surrounding scope.
eta-at : (B : Ty (Γ L.▻ a) b) →
  atTy (renTy (L.liftR L.wk) B) (L.var L.vz) ≡ B
eta-at B = sub-ren (L.liftR L.wk) (L.single (L.var L.vz)) B
  ∙ sub-ext (λ { L.vz → refl ; (L.vs v) → refl }) B ∙ sub-id B

ren-at : (r : L.Ren Γ Δ) (B : Ty (Γ L.▻ a) b) (x : L.Term Γ a) →
  renTy r (atTy B x) ≡ atTy (renTy (L.liftR r) B) (L.rename r x)
ren-at r B x = ren-sub (L.single x) r B ∙ sym (sub-ext (S.ren-single-var r x) B)
  ∙ sym (sub-ren (L.liftR r) (L.single (L.rename r x)) B)

sub-at : (θ : L.Sub Γ Δ) (B : Ty (Γ L.▻ a) b) (x : L.Term Γ a) →
  subTy θ (atTy B x) ≡ atTy (subTy (L.liftS θ) B) (L.substT θ x)
sub-at θ B x = sub-comp (L.single x) θ B ∙ sym (sub-ext (S.subst-single-var θ x) B)
  ∙ sym (sub-ext (S.under-beta-var θ (L.substT θ x)) B)
  ∙ sym (sub-comp (L.liftS θ) (L.single (L.substT θ x)) B)

private
  lift-index : {θ τ : L.Sub Γ Δ} →
    (∀ {c} (v : L.Var Γ c) → θ v L.≈ τ v) →
    ∀ {c} (v : L.Var (Γ L.▻ a) c) → L.liftS θ v L.≈ L.liftS τ v
  lift-index h L.vz = L.eq-refl
  lift-index h (L.vs v) = S.rename-eq L.wk (h v)

sub-index : {θ τ : L.Sub Γ Δ} → (∀ {c} (v : L.Var Γ c) → θ v L.≈ τ v) →
  (A : Ty Γ a) → subTy θ A ≅ subTy τ A
sub-index h name = eq-name
sub-index h (reply k) = eq-reply (S.pointwise-subst h k)
sub-index h (pi A B) = eq-pi (sub-index h A) (sub-index (lift-index h) B)
sub-index h (sigma A B) = eq-sigma (sub-index h A) (sub-index (lift-index h) B)

at-cong : {x y : L.Term Γ a} → x L.≈ y → (B : Ty (Γ L.▻ a) b) → atTy B x ≅ atTy B y
at-cong {x = x} {y} e B = sub-index (λ { L.vz → e ; (L.vs _) → L.eq-refl }) B
