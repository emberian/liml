{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubscopeProjection where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import DependentInterface
import GenerativeEmbedding
import GenerativeTelescope as G
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeSubscopePrograms as Program
open import GenerativeSupportClosure using (Closed)
import GenerativeEnvironmentExecution

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Sem = GenerativeEmbedding.Model K T Answers using (worlds; module D)
  private module I = DependentInterface.Model K T using (Map; identity; compose; syntax-map; on; env; tracks)
  private module Run = GenerativeEnvironmentExecution.Model K T Answers using (executable; written)

  module At {Γ} (s : C.ScopeCode Γ) where
    Cut : (m : M.Mask Γ) → Closed s m → G.Tel (M.select m)
    Cut m h = C.scope (Program.declarations s m h)

    module Move (m n : M.Mask Γ) (p : m M.⊆ n) (h : Closed s m) (k : Closed s n) where
      private module Syntax = Program.At s m n p h k using (small; large; r; σ; entries)

      project : I.Map (Sem.worlds (Cut m h)) (Sem.worlds (Cut n k))
      project = Run.executable {s = Syntax.small} {Syntax.large} Syntax.σ Syntax.entries

      written : Path (L.Sub (M.select m) (M.select n)) (I.syntax-map project) Syntax.σ
      written = Run.written {s = Syntax.small} {Syntax.large} Syntax.σ Syntax.entries

      -- The public map runs on the receiving world's own coordinates.
      coordinates : (z : _) → Path (Sem.D.Env (M.select m))
        (I.env (Sem.worlds (Cut m h)) (I.on project z))
        (Sem.D.renEnv Syntax.r (I.env (Sem.worlds (Cut n k)) z))
      coordinates z = sym (I.tracks project z) ∙ (λ i v → Sem.D.eval (written i v) (I.env (Sem.worlds (Cut n k)) z))
