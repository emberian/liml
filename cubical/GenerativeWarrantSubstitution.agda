{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Functions.FunExtEquiv using (funExtDep)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeSingleWarrants
import GenerativeVariableWarrants
import GenerativeSubBinderWarrants
import GenerativeStructuralArity
import GenerativeStructuralAt
import GenerativeStructuralTracks

import GenerativeWarrantSubstitutionCore

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = W.D
  module V = GenerativeStructuralArity.Model K T Answers
  module Payment = GenerativeVariableWarrants.Model K T Answers
  open GenerativeSubBinderWarrants.Model K T Answers using (under-sub-paid)
  module Bound = GenerativeStructuralAt.Model K T Answers
  module Tracks = GenerativeStructuralTracks.Model K T Answers
  open GenerativeSingleWarrants.Model K T Answers using (retag-warrant)

  -- The constructor induction can be compiled using its narrow dependencies.
  -- Clients retain the same public charts and conditional substitution theorem.
  open GenerativeWarrantSubstitutionCore.Model K T Answers public using (module At; module Conditional)
