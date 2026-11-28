{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingSynthesis where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; fiber; idEquiv; invEquiv; _∙ₑ_; invEq; retEq; secEq)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import ConversionSyntaxEditing using (Script)
import ConversionSyntaxEditing
import ConversionSyntaxEditingMerge
open ConversionSyntaxEditingMerge using (_∪_)
import ConversionSyntaxEditingPrograms
import ConversionSyntaxEditingRules

-- Every leaf is one independently selected inspection. At a join we
-- compare documents on the full part visible to both accumulated groups.
data Cover : Type₀ where
  leaf : Script → Cover
  join : Cover → Cover → Cover

scope : Cover → Script
scope (leaf s) = s
scope (join l r) = scope l ∪ scope r

data Member : Cover → Script → Type₀ where
  here : ∀ {s} → Member (leaf s) s
  left : ∀ {l r s} → Member l s → Member (join l r) s
  right : ∀ {l r s} → Member r s → Member (join l r) s

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  module M = ConversionSyntaxEditingMerge.At X F gate
  module P = ConversionSyntaxEditingPrograms.At X F gate

  module Pair {G} {Γ : E.M.Con G} {x A} (s t : Script) where
    Source = E.M.Body Γ x A
    PairDoc = M.Meeting Γ x A s t
    Residual : PairDoc → Type (ℓ-suc ℓ)
    Residual m = E.Fill (M.unite m)

    -- The two readers inspect the source separately.
    read-both : Source → PairDoc
    read-both b = fst (E.cut s b) , fst (E.cut t b) , M.common s t b

    -- The editor emits ordinary instructions in the grammar of residuals.
    program : (m : PairDoc) → P.Edit (P.slots (M.unite m)) (P.source Γ x A)
    program m = P.compile (M.unite m)

    produce : ∀ m → Residual m → Source
    produce m u = P.run (program m) (fst (P.layout (M.unite m)) u)

    checks : ∀ m u → read-both (produce m u) ≡ m
    checks m u = cong read-both (P.rebuilds (M.unite m) u) ∙ M.replay (snd (snd m)) u

    -- This particular emitted program produces every source with both
    -- recorded documents and their specified match. Its input space also
    -- captures all higher identifications between possible reconstructions.
    exact : (m : PairDoc) → Residual m ≃ fiber read-both m
    exact m = (λ u → produce m u , checks m u) , Proof.exact m
      where
      emit : Σ PairDoc Residual ≃ Source
      emit = (λ p → produce (fst p) (snd p)) , subst isEquiv
        (funExt (λ { (m , u) → sym (P.rebuilds (M.unite m) u) })) (snd (M.complete s t))
      module Proof = ConversionSyntaxEditingRules.Exact Residual emit read-both (λ { (m , u) → checks m u })

  module Network {G} (Γ : E.M.Con G) (x : G → X) (A : X → Type ℓ) where
    Source = E.M.Body Γ x A
    D = E.Doc Γ x A

    -- The carrier is a tuple of submitted leaf documents with a concrete
    -- path on every intersection. Keeping the paths permits higher evidence
    -- in keys and warrants to affect the merged dependent scope.
    presentation : (c : Cover) → Σ[ V ∈ Type (ℓ-suc ℓ) ] (V ≃ D (scope c))
    presentation (leaf s) = D s , idEquiv _
    presentation (join l r) =
      (Σ[ a ∈ fst L ] Σ[ b ∈ fst R ] Fits (fst (snd L) a) (fst (snd R) b)) ,
      (Σ-cong-equiv-snd (λ a → Σ-cong-equiv-fst {B = Fits (fst (snd L) a)} (snd R))
        ∙ₑ Σ-cong-equiv-fst {B = λ d → Σ (D (scope r)) (Fits d)} (snd L)
        ∙ₑ invEquiv (M.intersection (scope l) (scope r)))
      where
      L = presentation l
      R = presentation r
      Fits : D (scope l) → D (scope r) → Type (ℓ-suc ℓ)
      Fits a b = M.shared (scope l) (scope r) true a ≡ M.shared (scope l) (scope r) false b

    reported : ∀ {c s} → Member c s → fst (presentation c) → D s
    reported here d = d
    reported (left i) d = reported i (fst d)
    reported (right i) d = reported i (fst (snd d))

    independent : ∀ {c s} (i : Member c s) (d : fst (presentation c)) (b : Source) →
      fst (snd (presentation c)) d ≡ fst (E.cut (scope c) b) → reported i d ≡ fst (E.cut s b)
    independent here d b p = p
    independent (left {l} {r} i) (a , v , seam) b p =
      independent i a b
        (sym (cong fst (secEq seam-equiv combined))
         ∙ cong (λ h → fst (fst seam-equiv h)) p ∙ M.audit-left (scope l) (scope r) b)
      where
      seam-equiv = M.intersection {Γ = Γ} {x} {A} (scope l) (scope r)
      combined = fst (snd (presentation l)) a , fst (snd (presentation r)) v , seam
    independent (right {l} {r} i) (a , v , seam) b p =
      independent i v b
        (sym (cong (λ t → fst (snd t)) (secEq seam-equiv combined))
         ∙ cong (λ h → fst (snd (fst seam-equiv h))) p ∙ M.audit-right (scope l) (scope r) b)
      where
      seam-equiv = M.intersection {Γ = Γ} {x} {A} (scope l) (scope r)
      combined = fst (snd (presentation l)) a , fst (snd (presentation r)) v , seam

    module For (c : Cover) where
      Documents = fst (presentation c)
      assemble = snd (presentation c)
      Outstanding : Documents → Type (ℓ-suc ℓ)
      Outstanding d = E.Fill (fst assemble d)

      inspect : Source → Documents
      inspect b = invEq assemble (fst (E.cut (scope c) b))

      synthesize : ∀ d → Outstanding d → Source
      synthesize d u = P.run (P.compile doc) (fst (P.layout doc) u)
        where doc = fst assemble d

      checked : ∀ d u → inspect (synthesize d u) ≡ d
      checked d u = cong (λ b → invEq assemble (fst (E.cut (scope c) b))) (P.rebuilds doc u)
        ∙ cong (invEq assemble) (cong fst (E.cut-reclose doc u)) ∙ retEq assemble d
        where doc = fst assemble d

      read-leaf : ∀ {s} (i : Member c s) (b : Source) → reported i (inspect b) ≡ fst (E.cut s b)
      read-leaf i b = independent i (inspect b) b (secEq assemble (fst (E.cut (scope c) b)))

      audit-leaf : ∀ {s} (i : Member c s) (d : Documents) (u : Outstanding d) →
        fst (E.cut s (synthesize d u)) ≡ reported i d
      audit-leaf i d u = sym (read-leaf i (synthesize d u)) ∙ cong (reported i) (checked d u)

      exact : (d : Documents) → Outstanding d ≃ fiber inspect d
      exact d = (λ u → synthesize d u , checked d u) , Proof.exact d
        where
        raw = Σ-cong-equiv-fst {B = E.Fill} assemble ∙ₑ invEquiv (E.decompose {Γ = Γ} {x} {A} (scope c))
        emit : Σ Documents Outstanding ≃ Source
        emit = (λ p → synthesize (fst p) (snd p)) , subst isEquiv
          (funExt (λ { (d , u) → sym (P.rebuilds (fst assemble d) u) })) (snd raw)
        module Proof = ConversionSyntaxEditingRules.Exact Outstanding emit inspect
          (λ { (d , u) → checked d u })
