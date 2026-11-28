{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxOperandsCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxCapture
import ConversionSyntaxOperandsExecution

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module Cap = ConversionSyntaxCapture.Over Atom Edge m
  module F = Cap.Compiler.F
  module R = F.R

  module At (G : R.Gnd) where
    module VM = ConversionSyntaxOperandsExecution.Over.At Atom Edge m G
    module C = Cap.At G
    module P = VM.P
    module H = C.H

    -- Reload the code and row from the saved image, using the constructor-
    -- driven operand interpreter for the first and every subsequent command.
    resume : ∀ {B z} → C.Image B z → P.Program B z
    resume (C.save-image l body row) = VM.run body row
    resume-exact : ∀ {B z} (j : C.Image B z) → resume j ≡ C.restore j
    resume-exact (C.save-image l body row) = VM.adequate body row

    -- Transport the complete archive operation before accepting a receipt.
    -- Its dependent result stores the image at the original reached cut.
    module Capture {Ω z A} (layout : Cap.Layout Ω) (body : F.Focused Ω z A) (row : Ω G)
        (played : P.Program (A G row) (z G row)) (compiled : played ≡ VM.E.exec body row)
        (n : ℕ) (prefix : H.Trace n played) where
      private
        at-cut : C.Archives n played
        at-cut = subst (C.Archives n) (sym compiled) (C.archive n layout body row)
      image : C.Image (A G row) (fst (H.after n played prefix))
      image = fst (at-cut prefix)

      at-original-cut : resume image ≡ snd (H.after n played prefix)
      at-original-cut = resume-exact image ∙ snd (at-cut prefix)

    module Actual {Ω z A} (layout : Cap.Layout Ω) (body : F.Focused Ω z A) (row : Ω G)
      (n : ℕ) (prefix : H.Trace n (VM.run body row)) =
      Capture layout body row (VM.run body row) (VM.adequate body row) n prefix

    module Source {Γ x a} (s : R.Src.Code Γ x a) (γ : R.O.Sem.Env G Γ)
        (n : ℕ) (prefix : H.Trace n (VM.Run.run s γ)) where
      module Saved = C.Source s γ n prefix
      image = Saved.saved
      at-original-cut : resume image ≡ snd (H.after n (VM.Run.run s γ) prefix)
      at-original-cut = resume-exact image ∙ Saved.original-residual
