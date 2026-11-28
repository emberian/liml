{-# OPTIONS --cubical --safe --guardedness #-}
module ForkMerge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import FiberGrowth
import ResidentProtocol

-- Two forks may share additional cases when they meet again. The old
-- agreement is part of the saved state. A new comparison must extend it
-- on every identification between an old and a newly shared case.
module Overlap {o n b : Level} {O : Type o} {N : Type n} {B : Type b}
               (old : B → O) (fresh : B → N) where
  Common = Pushout old fresh

  module Join {l r : Level} {L : Type l} {R : Type r}
              (left : Common → L) (right : Common → R) where
    Space = Pushout left right

    module Data {e : Level} (E : Space → Type e) where
      module M = FiberGrowth.Growth left right E
      Sides = M.Saved × M.Added

      Agreement : Sides → Common → Type e
      Agreement (s , t) z = PathP (λ i → E (push z i)) (s (left z)) (t (right z))

      Old : Sides → Type (ℓ-max o e)
      Old sides = (z : O) → Agreement sides (inl z)

      Archive = Σ Sides Old

      Residual : Archive → Type (ℓ-max e (ℓ-max b n))
      Residual (sides , kept) = FiberGrowth.Growth.Residual old fresh (Agreement sides) kept

      freeze : M.Section → Archive
      freeze h = ((λ x → h (inl x)) , (λ y → h (inr y))) , (λ z i → h (push (inl z) i))

      merge : (a : Archive) → Residual a → M.Section
      merge ((s , t) , kept) (new , seam) = M.extend s (t , comparison)
        where
        comparison : (z : Common) → Agreement (s , t) z
        comparison (inl z) = kept z
        comparison (inr z) = new z
        comparison (push z i) = seam z i

      recover : (h : M.Section) → Residual (freeze h)
      recover h = (λ n j → h (push (inr n) j)) , (λ b i j → h (push (push b i) j))

      restore : (h : M.Section) → merge (freeze h) (recover h) ≡ h
      restore h k (inl x) = h (inl x)
      restore h k (inr y) = h (inr y)
      restore h k (push (inl z) j) = h (push (inl z) j)
      restore h k (push (inr z) j) = h (push (inr z) j)
      restore h k (push (push z i) j) = h (push (push z i) j)

      layout : M.Section ≃ Σ Archive Residual
      layout = isoToEquiv (iso (λ h → freeze h , recover h) (λ u → merge (fst u) (snd u))
                               (λ _ → refl) restore)

      -- The homotopy fiber fixes both local programs AND their saved
      -- comparison, including the proof that the merged section has
      -- exactly this archive upon restriction.
      complete : (a : Archive) → fiber freeze a ≃ Residual a
      complete a = Σ-cong-equiv-fst {B = λ d → fst d ≡ a} layout
                   ∙ₑ invEquiv (fiberProjEquiv Archive Residual a)

      old-agreement : (a : Archive) (d : Residual a) (z : O)
        → (λ j → merge a d (push (inl z) j)) ≡ snd a z
      old-agreement a d z = refl

      born-agreement : (a : Archive) (d : Residual a) (z : N)
        → (λ j → merge a d (push (inr z) j)) ≡ fst d z
      born-agreement a d z = refl

      interchange : (a : Archive) (d : Residual a) (z : B)
        → (λ i j → merge a d (push (push z i) j)) ≡ snd d z
      interchange a d z = refl

    -- Transform the two programs, their archived comparison, and each
    -- new obligation where it lives. A view may use the particular cut.
    module Map {e f : Level} {E : Space → Type e} {F : Space → Type f}
               (act : (z : Space) → E z → F z) where
      module Src = Data E
      module Dst = Data F

      sides : Src.Sides → Dst.Sides
      sides (s , t) = (λ x → act (inl x) (s x)) , (λ y → act (inr y) (t y))

      agreement : {st : Src.Sides} (z : Common)
                → Src.Agreement st z → Dst.Agreement (sides st) z
      agreement z p i = act (push z i) (p i)

      archive : Src.Archive → Dst.Archive
      archive (st , kept) = sides st , (λ z → agreement {st = st} (inl z) (kept z))

      residual : (a : Src.Archive) → Src.Residual a → Dst.Residual (archive a)
      residual a (new , seam) = (λ z → agreement {st = fst a} (inr z) (new z)) ,
                                (λ b i → agreement {st = fst a} (push b i) (seam b i))

      commutes : (a : Src.Archive) (d : Src.Residual a) (z : Space)
               → Dst.merge (archive a) (residual a d) z ≡ act z (Src.merge a d z)
      commutes a d (inl x) = refl
      commutes a d (inr y) = refl
      commutes a d (push (inl x) i) = refl
      commutes a d (push (inr y) i) = refl
      commutes a d (push (push b i) j) = refl

    module Programs {w c r′ : Level} (S : ResidentProtocol.Signature w c r′) where
      module P = ResidentProtocol.Protocol S
      Branch : ∀ {a} → (P.World → Type a) → Type (ℓ-max w (ℓ-max c (ℓ-max r′ a)))
      Branch A = Σ P.World (P.Program A)

      module Continue {a b′ : Level} {A : P.World → Type a} {B′ : P.World → Type b′}
                      (k : Space → (w : P.World) → A w → P.Program B′ w) where
        bind : (z : Space) → Branch A → Branch B′
        bind z (cut , body) = cut , P.bind body (k z)

        module Action = Map {E = λ _ → Branch A} {F = λ _ → Branch B′} bind
        open Action using (archive; residual)
        module Src = Action.Src
        module Dst = Action.Dst

        -- A received repair remains usable after sequencing an arbitrary
        -- dependent command. The old cut, every issued request, and the
        -- replies to the newly sequenced program are accounted for.
        executions : (a : Src.Archive) (d : Src.Residual a) (z : Space) →
          P.Play (snd (Dst.merge (archive a) (residual a d) z)) ≃
          P.TwoPlays (k z) (snd (Src.merge a d z))
        executions a d z = pathToEquiv
          (cong (λ (branch : Branch B′) → P.Play (snd branch)) (Action.commutes a d z))
          ∙ₑ P.sequence-equiv (k z) (snd (Src.merge a d z))
          where open import Cubical.Foundations.Univalence using (pathToEquiv)
