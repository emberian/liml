{-# OPTIONS --cubical --safe --guardedness #-}
module QuotedSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (true; false; _or_)
open import Cubical.Data.Unit.Base using (tt*)
import QuotedResident

-- A syntax-directed transformation on quotation. Substitution is inserted
-- as an explicit node; its code is lifted when a demand binds a new reply.
module Action {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module Q = QuotedResident.Reflection X F gate
  open Q using (module R; module L; module M)

  private variable
    G D H : Type ℓ
    B : M.Fam G
    t : M.Section B
    s : D → G
    r : H → D

  assemble : {a : L.Sort} (op : L.Shape a) → L.Slots R.Code (L.children op) → R.Code a
  assemble op args = R.node op (R.P.lookup {R = R.Code} (L.children op) args)

  inst : R.Code (L.tmS G B t) → R.Code (L.subS D G s) →
    R.Code (L.tmS D (λ d → B (s d)) (λ d → t (s d)))
  inst {G = G} {B = B} {t = v} {D = D} {s = s} t σ =
    assemble (L.node-inst {D = G} {G = D} {A = B} {t = v} {s = s}) (t , σ , tt*)

  after : R.Code (L.subS D G s) → R.Code (L.subS H D r) →
    R.Code (L.subS H G (λ h → s (r h)))
  after {D = D} {G = G} {s = s} {H = H} {r = r} σ τ =
    assemble (L.node-after {D = H} {G = D} {H = G} {s = s} {r = r}) (σ , τ , tt*)

  under : ∀ {G D : Type ℓ} {s : D → G} {B : M.Fam G} → R.Code (L.subS D G s) →
    R.Code (L.subS (Σ D (λ d → B (s d))) (Σ G B) (λ z → s (fst z) , snd z))
  under {G} {D} {s} {B} σ = assemble
    (L.node-cons {D = Σ D (λ d → B (s d))} {G = G} {A = B} {s = λ z → s (fst z)} {t = snd})
    (after σ (assemble (L.node-wk {G = D} {A = λ d → B (s d)}) tt*) ,
     assemble (L.node-top {D = D} {A = λ d → B (s d)}) tt* , tt*)

  reindex : ∀ {x A} → Q.Code {G} x A → R.Code (L.subS D G s) → Q.Code (λ d → x (s d)) A
  reindex (Q.retᶜ t) σ = Q.retᶜ (inst t σ)
  reindex (Q.branchᶜ f arms) σ = Q.branchᶜ (inst f σ) (λ bit → reindex (arms bit) σ)
  reindex (Q.requestᶜ k w route b) σ =
    Q.requestᶜ (inst k σ) (inst w σ) (inst route (under σ)) (reindex b (under σ))

  read-reindex : ∀ {x A} (Γ : M.Con G) (Δ : M.Con D)
    (c : Q.Code x A) (σ : R.Code (L.subS D G s)) →
    Q.readBody Δ (reindex c σ) ≡
      M.specialiseBody {Δ = Δ} (Q.readBody Γ c) (R.decode (L.subS D G s) σ)
  read-reindex Γ Δ (Q.retᶜ t) σ = refl
  read-reindex Γ Δ (Q.branchᶜ f arms) σ i =
    M.choose (R.decode (L.tmS _ _ _) (inst f σ)) (λ bit → read-reindex Γ Δ (arms bit) σ i)
  read-reindex Γ Δ (Q.requestᶜ k w route b) σ i =
    M.demand (R.decode (L.tmS _ _ _) (inst k σ)) (R.decode (L.tmS _ _ _) (inst w σ))
      (R.decode (L.tmS _ _ _) (inst route (under σ))) (read-reindex
      (M.extend Γ (M.evidence (R.decode (L.tmS _ _ _) k)))
      (M.extend Δ (M.evidence (R.decode (L.tmS _ _ _) (inst k σ))))
      b (under σ) i)

  quote-reindex : ∀ {x A} (Γ : M.Con G) (Δ : M.Con D)
    (b : M.Body Γ x A) (σ : M.Sub D G s) →
    Q.quoteBody (M.specialiseBody {Δ = Δ} b σ) ≡
      reindex (Q.quoteBody b) (R.encode (L.subS D G s) σ)
  quote-reindex Γ Δ b σ = cong Q.quoteBody
    ((λ i → M.specialiseBody {Δ = Δ} (Q.body-roundtrip b (~ i))
        (R.decode-encode (L.subS _ _ _) σ (~ i)))
     ∙ sym (read-reindex Γ Δ (Q.quoteBody b) (R.encode (L.subS _ _ _) σ)))
    ∙ Q.code-roundtrip Δ (reindex (Q.quoteBody b) (R.encode (L.subS _ _ _) σ))

  demand-invariant : ∀ {x A} (c : Q.Code {G} x A) (σ : R.Code (L.subS D G s)) →
    Q.containsDemand (reindex c σ) ≡ Q.containsDemand c
  demand-invariant (Q.retᶜ _) σ = refl
  demand-invariant (Q.branchᶜ _ arms) σ i =
    demand-invariant (arms true) σ i or demand-invariant (arms false) σ i
  demand-invariant (Q.requestᶜ _ _ _ _) σ = refl

  -- The two raw trees retain the different substitution histories. Their
  -- decoded programs agree, including all reply-dependent continuations.
  reindex-compose : ∀ {x A} (Γ : M.Con G) (Δ : M.Con D) (Θ : M.Con H)
    (c : Q.Code x A) (σ : R.Code (L.subS D G s)) (τ : R.Code (L.subS H D r)) (h : H) →
    M.denote (Q.readBody Θ (reindex (reindex c σ) τ)) h ≡
    M.denote (Q.readBody Θ (reindex c (after σ τ))) h
  reindex-compose {s = s} {r = r} Γ Δ Θ c σ τ h =
    agree Δ Θ (reindex c σ) τ h ∙ agree Γ Δ c σ (r h) ∙ sym (agree Γ Θ c (after σ τ) h)
    where
    agree : ∀ {G D x A s} (Γ : M.Con G) (Δ : M.Con D) (b : Q.Code x A)
      (ρ : R.Code (L.subS D G s)) (d : D) →
      M.denote (Q.readBody Δ (reindex b ρ)) d ≡ M.denote (Q.readBody Γ b) (s d)
    agree Γ Δ b ρ d = cong (λ t → M.denote t d) (read-reindex Γ Δ b ρ)
      ∙ M.specialise-sound {Δ = Δ} (Q.readBody Γ b) (R.decode (L.subS _ _ _) ρ) d
