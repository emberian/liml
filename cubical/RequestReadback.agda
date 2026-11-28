{-# OPTIONS --cubical --safe --guardedness #-}
module RequestReadback where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
import ResidentLanguage
import SourceEquations
import ConversionWitness
import PureConversionChains
import RequestConversion

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module W = ConversionWitness.Reify X F
  module N = PureConversionChains.Normalization X F
  module C = RequestConversion.At X F gate

  private variable
    G : Type ℓ
    T : Fam G
    u v : Section T
    a : Tm G T u
    b : Tm G T v

  -- Inversion and composition become explicit resident path constructors.
  -- Each atom carries its indexed conversion for use by the interpreter.
  emit-edge : (e : N.Edge G a b) → Tm G (λ g → meaning a g ≡ meaning b g) (sound (N.quote-edge e))
  emit-edge (N.rule e _) = W.reflect e

  emit-step : (e : N.Signed G a b) → Tm G (λ g → meaning a g ≡ meaning b g) (sound (N.quote-step e))
  emit-step (N.forward e) = emit-edge e
  emit-step (N.backward e) = pathSym (emit-edge e)

  emit-chain : {s t : N.Node G T} (xs : N.Walk N.Relation s t) →
               Tm G (λ g → fst s g ≡ fst t g) (sound (N.readback {a = snd s} {b = snd t} xs))
  emit-chain (N.nil {a = vertex}) = pathRefl (snd vertex)
  emit-chain (e N.▹ xs) = pathThen (emit-step e) (emit-chain xs)

  module Along {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
                   (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                   (ky : Tm G (λ _ → X) y) (e : W.Derivation (L.Request.key d) ky)
                   (chain : N.Chain G (L.Request.key d) ky)
                   (preserves : (g : G) → sound (N.readback chain) g ≡ sound (W.rule e) g) where
    module Original = C.Key d ky (W.program e)
    module Normal = C.Key d ky (emit-chain chain)

    -- Replaying the normalised derivation changes the path presentation.
    -- Its coherence cell moves the complete request, including its binder.
    open C.Square d ky (emit-chain chain) (W.program e)
                  preserves public using (coherent; program-square)

    packet-preserved : (g : G) → C.packet Normal.changed g ≡ C.packet Original.changed g
    packet-preserved g i = fst (coherent g i)
