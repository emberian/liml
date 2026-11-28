{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopeChain where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import DependentInterface
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSubscopeWords as Words
import GenerativeSubscopePrograms as Program
open import GenerativeSupportClosure using (Closed)
import GenerativeSubscopeProjection
import GenerativeNeutralExecution

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module I = DependentInterface.Model K T using (identity; compose)
  private module Run = GenerativeSubscopeProjection.Model K T Answers using (module At)
  private module R = GenerativeNeutralExecution.Model K T Answers using (module Chain; module Identity)

  module At {Γ} (s : C.ScopeCode Γ) where
    open Run.At s public using (Cut; module Move)

    module Unit (m : M.Mask Γ) (h : Closed s m) where
      private
        module F = Program.At s m m (M.reflM m) h h using (small; r; entries)
        module N = R.Identity F.small (λ v → L.head (F.r v)) using (unit)

      identity = N.unit F.entries (Words.At.identity m)

    open Unit public using (identity)

    module Chain (m n t : M.Mask Γ) (p : m M.⊆ n) (q : n M.⊆ t) (r : m M.⊆ t)
      (h : Closed s m) (k : Closed s n) (l : Closed s t) where
      private
        module F = Program.At s m n p h k using (small; large; σ; entries)
        module H = Program.At s n t q k l using (large; σ; entries)
        module J = Program.At s m t r h l using (r; entries)
        module N = R.Chain F.small F.large H.large F.σ H.σ (λ v → L.head (J.r v)) using (fusion)

      -- N.fusion compares the complete independently paid executable
      -- maps, including their higher receipts and clock tracks.
      fusion = N.fusion F.entries H.entries J.entries (Words.At.chain m n t p q r)
