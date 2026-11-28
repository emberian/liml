{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchWordsExecution where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeSequenceEncoding as Names
import GenerativeBranchSource as S
import GenerativeBranchArchive as B
import GenerativeBranchRun
import GenerativeBranchReadback
import GenerativeBranchWords

module Protocol {Addr : Type} (methods : Names.Names Addr) where
  private module Wire = GenerativeBranchWords.Protocol methods using (send; Accepted; unique)

  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private module M = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; module Installed)

    module Installed (table : M.M.Installation) where
      private module VM = M.Installed table using (Resident; run)
      private module Read = GenerativeBranchReadback.Model.Installed Addr K T Answers table using (same)

      receive : ∀ {Γ} {s : G.Tel Γ} {ws} → Wire.Accepted s ws → M.Environment s → (c : K) → VM.Resident c
      receive {s = s} (b , _ , ok) = VM.run (B.reopen s b ok)

      -- Independent parsers and local checkers can use their own receipt.
      -- Their open machine agrees all the way through the particular
      -- future demands and method permits selected by each arrival.
      sound : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (src : S.Block Addr s)
        (ok : Wire.Accepted s (Wire.send (B.archive src))) (e : M.Environment s) (c : K) →
        VM.run src e c ≡ receive ok e c
      sound {s = s} V src (w , code , h) e c =
        Read.same V src (transport (cong (B.Receipt s) path) h) e c ∙
        (λ i → VM.run (B.reopen s (path (~ i)) (transport-filler (cong (B.Receipt s) path) h (~ i))) e c)
        where path = Wire.unique code
