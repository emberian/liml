{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedClientInterface where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.HITs.SetQuotients as Q

-- A test consists of independently authored client code, the entire input
-- evidence and a public observation. A test may expose any set-valued
-- observation of the run; the observed type may depend on the test.
module Exports {p c o} (Provider : Type p) (Test : Type c)
  (Result : Test → Type o) (result-set : ∀ t → isSet (Result t))
  (invoke : Provider → (t : Test) → Result t) where

  Same : Provider → Provider → Type _
  Same d e = (t : Test) → invoke d t ≡ invoke e t

  Public = Provider Q./ Same

  publish : Provider → Public
  publish = Q.[_]

  use : (t : Test) → Public → Result t
  use t = Q.rec (result-set t) (λ d → invoke d t) (λ _ _ eq → eq t)

  beta : ∀ d t → use t (publish d) ≡ invoke d t
  beta _ _ = refl

  -- Abstract classes coincide precisely when every independent test at
  -- this interface agrees. The quotient eliminator yields the
  -- observation, without recovering an executable implementation.
  fully-abstract : (d e : Provider) → (publish d ≡ publish e) ≃ Same d e
  fully-abstract d e = propBiimpl→Equiv (Q.squash/ _ _) (isPropΠ (λ t → result-set t _ _))
    (λ path t → cong (use t) path) (Q.eq/ d e)

  -- A heap snapshot can contain more information or an executable generic
  -- registry. Put its entire exported interface in Package. Specialization
  -- is the old machine's own implementation of a fixed, known provider.
  module Link {k b} (Code : Test → Type k) (observe : (t : Test) → Code t → Result t)
    (compile : (d : Provider) (t : Test) → Code t)
    (correct : ∀ d t → observe t (compile d t) ≡ invoke d t)
    (Package : Type b) (export : Provider → Package) where

    Compiler = Σ[ lower ∈ (Package → (t : Test) → Code t) ]
      ((d : Provider) (t : Test) → observe t (lower (export d) t) ≡ invoke d t)

    Compatible = (d e : Provider) → export d ≡ export e → Same d e

    necessary : Compiler → Compatible
    necessary (lower , law) d e eq t =
      sym (law d t) ∙ cong (λ view → observe t (lower view t)) eq ∙ law e t

    -- Supplying a representative linked provider for every package is a
    -- constructive assumption. The generated object is executable old code.
    module Section (load : Package → Provider)
      (reload : ∀ d → export (load (export d)) ≡ export d) where

      sufficient : Compatible → Compiler
      sufficient respect = (λ pkg t → compile (load pkg) t) ,
        λ d t → correct (load (export d)) t ∙ respect (load (export d)) d (reload d) t

      recompiles : Compiler → Compiler
      recompiles installed = sufficient (necessary installed)
