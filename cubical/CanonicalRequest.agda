{-# OPTIONS --cubical --safe --guardedness #-}
module CanonicalRequest where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import PureLambdaNormal as K
import PureLambdaEquations as E
import PureLambdaEmbedding
import ConversionWitness
import ResidentLanguage
import SourceEquations
import RequestConversion

-- A computed common key for open higher-order key expressions. The body
-- below the binder can still use the full resident language.
module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module B = PureLambdaEmbedding.AtCut X F
  module C = RequestConversion.At X F gate
  module W = ConversionWitness.Reify X F

  module Open (Γ : K.Ctx) (t : K.Term Γ K.key) (A : X → Type ℓ) where
    G = B.World Γ
    x = B.cut Γ
    Replies = Σ G (λ g → F (B.run t g))

    -- Include syntax as well as meaning in the public key.
    Head = Σ[ y ∈ (G → X) ] Tm G (λ _ → X) y
    head : K.Nf Γ K.key → Head
    head n = B.run (K.embed n) , B.resident (K.embed n)

    common-head : (u : K.Term Γ K.key) → t K.≈ u → head (K.nf t) ≡ head (K.nf u)
    common-head u e = cong head (E.nf-invariant e)

    module Source {w : (g : G) → F (gate (x g) (B.run t g))} {r : Replies → X}
                  (permit : Tm G (λ g → F (gate (x g) (B.run t g))) w)
                  (route : Tm Replies (λ _ → X) r)
                  (k : Body (extend (B.context Γ) (evidence (B.resident t))) r A) where
      original : L.Request {Γ = B.context Γ} {x = x} {A = A}
      original = L.request (B.resident t) permit route k

      module Canonical = C.Key original (snd (head (K.nf t)))
                           (W.boundary (B.resident t) (B.resident-normalizes t))

      -- A caller may specify a particular route from t through u.
      -- On the common head, composing this route retains its own history.
      module Via (u : K.Term Γ K.key) (e : t K.≈ u) where
        module Change = C.Chain original (B.resident u) (snd (head (K.nf u)))
                         (W.boundary (B.resident t) (B.resident-conversion e))
                         (W.boundary (B.resident u) (B.resident-normalizes u))

        same-source-head : Path Head
          (L.Request.nameOf Canonical.changed , L.Request.key Canonical.changed)
          (L.Request.nameOf Change.Twice.changed , L.Request.key Change.Twice.changed)
        same-source-head = common-head u e
