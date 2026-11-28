{-# OPTIONS --cubical --safe --guardedness #-}
module CellularSignatureGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr; rec)
open import ReflectedCellularSignature using (module Cells)

-- The two relation declarations share a vertex and its generators. Adding
-- faces introduces paths between ways of following those generators.
module Attach {g r t} (G : Type g) (R : Type r) (T : Type t)
  (s n w e : R → G) (s' n' w' e' : T → G) where
  module Old = Cells G R s n w e
  module New = Cells G (R ⊎ T) (rec s s') (rec n n') (rec w w') (rec e e')

  include : Old.Space → New.Space
  include Old.point = New.point
  include (Old.step x j) = New.step x j
  include (Old.face q i j) = New.face (inl q) i j

  module At {p} (P : New.Space → Type p) where
    Saved = (x : Old.Space) → P (include x)
    Section = (z : New.Space) → P z
    restrict : Section → Saved
    restrict h x = h (include x)

    -- These four sides are computed from the actual *saved program* on
    -- its old generator paths. They cannot be chosen afresh at repair time.
    Repairs : Saved → Type _
    Repairs h = (q : T) → SquareP (λ i j → P (New.face (inr q) i j))
      (cong h (Old.step (s' q))) (cong h (Old.step (n' q)))
      (cong h (Old.step (w' q))) (cong h (Old.step (e' q)))

    observe : (h : Section) → Repairs (restrict h)
    observe h q i j = h (New.face (inr q) i j)

    extend : (h : Saved) → Repairs h → Section
    extend h d New.point = h Old.point
    extend h d (New.step x j) = h (Old.step x j)
    extend h d (New.face (inl q) i j) = h (Old.face q i j)
    extend h d (New.face (inr q) i j) = d q i j

    restores : (h : Saved) (d : Repairs h) (z : Old.Space) → restrict (extend h d) z ≡ h z
    restores h d Old.point = refl
    restores h d (Old.step x j) = refl
    restores h d (Old.face q i j) = refl

    private
      round : (h : Section) (z : New.Space) → extend (restrict h) (observe h) z ≡ h z
      round h New.point = refl
      round h (New.step x j) = refl
      round h (New.face (inl q) i j) = refl
      round h (New.face (inr q) i j) = refl

      recover : (d : Σ Saved Repairs) →
        (restrict (extend (fst d) (snd d)) , observe (extend (fst d) (snd d))) ≡ d
      recover (h , d) i .fst z = restores h d z i
      recover (h , d) i .snd q = d q

    all-sections : Section ≃ Σ Saved Repairs
    all-sections = isoToEquiv (iso (λ h → restrict h , observe h) (λ d → extend (fst d) (snd d))
      recover (λ h → funExt (round h)))

    obligations : (saved : Saved) → fiber restrict saved ≃ Repairs saved
    obligations saved = Σ-cong-equiv-fst {B = λ d → fst d ≡ saved} all-sections
      ∙ₑ invEquiv (fiberProjEquiv Saved Repairs saved)
