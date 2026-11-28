{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundMapPresentation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import Cubical.HITs.SetQuotients as Quot
import PureLambdaSyntax as L
import PureLambdaStructure as S
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Scope
import GenerativeGroundOwnership as O
import GenerativeGroundSelectors as Q
import GenerativeGroundMap as M

private variable
  Γ Δ : L.Ctx
  a : L.Ty

private
  Atomic : L.Ty → Type
  Atomic L.key = Unit
  Atomic L.ticket = Unit
  Atomic (_ L.⇒ _) = ⊥
  Atomic (_ L.⊗ _) = ⊥

  atomic : Q.Ground Γ → L.Var Γ a → Atomic a
  atomic Q.emptyG ()
  atomic (Q.keyG g) L.vz = tt
  atomic (Q.keyG g) (L.vs v) = atomic g v
  atomic (Q.ticketG g) L.vz = tt
  atomic (Q.ticketG g) (L.vs v) = atomic g v

write : {α : O.Layout Γ} {β : O.Layout Δ} → Q.Ground Γ → M.Map α β → L.Sub Γ Δ
write g f {L.key} v = L.var (M.keys f v)
write g f {L.ticket} v = L.var (M.tickets f v)
write g f {_ L.⇒ _} v = rec (atomic g v)
write g f {_ L.⊗ _} v = rec (atomic g v)

private
  enter : {T : G.Tel Γ} {U : G.Tel Δ} {A : G.Ty Γ a} (σ : L.Sub (Γ L.▻ a) Δ) →
    Scope.SubFit T U (λ v → σ (L.vs v)) → G.Has U (G.subTy (λ v → σ (L.vs v)) A) (σ L.vz) →
    Scope.SubFit (G.snoc T A) U σ
  enter {A = A} σ fit top L.vz = Scope.retag (sym (C.sub-ren L.wk σ A)) top
  enter {T = T} σ fit top (L.vs v) = Scope.retag (sym (C.sub-ren L.wk σ (G.lookup T v))) (fit v)

  -- Selectors at key and ticket arities are literal variables. The prefix
  -- induction checks the old key program before converting the new ticket.
  pay : (g : Q.Ground Γ) (h : Q.Ground Δ) {T : G.Tel Γ} (V : G.Valid T) (U : G.Tel Δ)
    (f : M.Map (O.lower-layout g T) (O.lower-layout h U)) (σ : L.Sub Γ Δ) →
    (∀ v → σ v ≡ L.var (M.keys f v)) → (∀ v → σ v ≡ L.var (M.tickets f v)) → Scope.SubFit T U σ
  pay Q.emptyG h G.rootV U f σ k t ()
  pay (Q.keyG g) h (G.snocV {T = T} V G.nameF) U f σ k t = enter σ prefix top
    where
    prefix-map = M.mapping (λ v → M.keys f (L.vs v)) (λ v → M.tickets f (L.vs v)) (λ v → M.owns f (L.vs v))
    prefix = pay g h V U prefix-map (λ v → σ (L.vs v)) (λ v → k (L.vs v)) (λ v → t (L.vs v))
    top = subst (G.Has U G.name) (sym (k L.vz))
      (Scope.retag (M.only-name (G.lookup U (M.keys f L.vz))) (G.var (M.keys f L.vz)))
  pay (Q.ticketG g) h (G.snocV {T = T} V (G.replyF {k = q} d)) U f σ k t = enter σ prefix top
    where
    prefix-map = M.mapping (λ v → M.keys f (L.vs v)) (λ v → M.tickets f (L.vs v)) (λ v → M.owns f (L.vs v))
    old : L.Sub _ _
    old v = σ (L.vs v)
    prefix = pay g h V U prefix-map old (λ v → k (L.vs v)) (λ v → t (L.vs v))
    v = M.tickets f L.vz
    slot = Q.key-slot g q
    change : L.var (O.owner (O.lower-layout h U) v) L.≈ L.substT old q
    change = L.eq-trans (S.eq-path (cong L.var (M.owns f L.vz) ∙ sym (k (L.vs slot))))
                        (L.eq-sym (S.subst-eq old (Q.key-eq g q)))
    top = subst (G.Has U (G.reply (L.substT old q))) (sym (t L.vz))
      (G.conv (C.eq-trans (O.lookup-owner h U v) (G.eq-reply change))
              (G.replyF (Scope.substituteHas prefix d)) (G.var v))

-- Work with abstract carriers during quotient elimination. The inverse
-- laws then use only the section and the conversion of representatives.
private
  module Classification (A B : Type) (R : A → A → Type) (setB : isSet B)
    (compile : A → B) (respect : ∀ x y → R x y → compile x ≡ compile y)
    (present : B → A) (section : ∀ y → compile (present y) ≡ y)
    (represented : ∀ x → R (present (compile x)) x) where
    descend : A Quot./ R → B
    descend = Quot.rec setB compile respect
    classify : (A Quot./ R) ≃ B
    classify = isoToEquiv (iso descend (λ y → Quot.[ present y ]) section
      (Quot.elimProp (λ q → Quot.squash/ _ q) (λ x → Quot.eq/ _ x (represented x))))

module Present {Γ Δ} (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ) where
  Candidate = M.Map (O.lower-layout g T) (O.lower-layout h U)

  certify : (V : G.Valid T) (f : Candidate) → Scope.SubFit T U (write g f)
  certify V f = pay g h V U f (write g f) (λ _ → refl) (λ _ → refl)

  section : (V : G.Valid T) (W : G.Valid U) (f : Candidate) →
    M.realize g h T U W (write g f) (certify V f) ≡ f
  section V W f = M.map-path (λ _ → refl) (λ _ → refl)

  -- Equality of maps detects exactly pointwise beta-eta conversion of
  -- replacement programs. Payments themselves are retained by the source.
  reflects : (W : G.Valid U) (σ τ : L.Sub Γ Δ) (c : Scope.SubFit T U σ) (d : Scope.SubFit T U τ) →
    M.realize g h T U W σ c ≡ M.realize g h T U W τ d →
    ∀ {a} (v : L.Var Γ a) → σ v L.≈ τ v
  reflects W σ τ c d p {L.key} v = L.eq-trans (Q.key-eq h (σ v))
    (L.eq-trans (S.eq-path (cong (λ f → L.var (M.keys f v)) p)) (L.eq-sym (Q.key-eq h (τ v))))
  reflects W σ τ c d p {L.ticket} v = L.eq-trans (Q.ticket-eq h (σ v))
    (L.eq-trans (S.eq-path (cong (λ f → L.var (M.tickets f v)) p)) (L.eq-sym (Q.ticket-eq h (τ v))))
  reflects W σ τ c d p {_ L.⇒ _} v = rec (atomic g v)
  reflects W σ τ c d p {_ L.⊗ _} v = rec (atomic g v)

  -- This quotient identifies payments only through the written replacement
  -- terms. It describes the observable slot action on a ground cut.
  PaidSub = Σ[ σ ∈ L.Sub Γ Δ ] Scope.SubFit T U σ
  Converts : PaidSub → PaidSub → Type
  Converts c d = ∀ {a} (v : L.Var Γ a) → fst c v L.≈ fst d v
  Classes = PaidSub Quot./ Converts

  module Valid (V : G.Valid T) (W : G.Valid U) where
    compile : PaidSub → Candidate
    compile (σ , c) = M.realize g h T U W σ c
    present : Candidate → PaidSub
    present f = write g f , certify V f
    present-read : (c : PaidSub) → Converts (present (compile c)) c
    present-read (σ , c) {L.key} v = L.eq-sym (Q.key-eq h (σ v))
    present-read (σ , c) {L.ticket} v = L.eq-sym (Q.ticket-eq h (σ v))
    present-read c {_ L.⇒ _} v = rec (atomic g v)
    present-read c {_ L.⊗ _} v = rec (atomic g v)

    abstract
      preserves : (c d : PaidSub) → Converts c d → compile c ≡ compile d
      preserves c d e = M.map-path {f = compile c} {g = compile d}
        (λ v → M.key-cong h {x = fst c v} {y = fst d v} (e {L.key} v))
        (λ v → M.ticket-cong h {x = fst c v} {y = fst d v} (e {L.ticket} v))

      retracts : (f : Candidate) → compile (present f) ≡ f
      retracts f = M.map-path {f = compile (present f)} {g = f} (λ _ → refl) (λ _ → refl)

    private
      module Result = Classification PaidSub Candidate Converts
        (M.map-set {α = O.lower-layout g T} {β = O.lower-layout h U})
        compile preserves present retracts (λ c {a} v → present-read c {a} v) using (classify)
    open Result public using () renaming (classify to presentation)
