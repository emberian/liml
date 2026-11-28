{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEnvironmentRelay where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeEnvironmentMap
import GenerativeEnvironmentStore
import GenerativeEnvironmentComposition
import DependentInterface
import DependentInterfaceCompositionLaw

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Maps = GenerativeEnvironmentMap.Model Key Ticket Answers using (execute)
  module C = GenerativeEnvironmentComposition.Model Key Ticket Answers using (module Chain)
  module Stores = GenerativeEnvironmentStore.Model Key Ticket Answers using (store)
  module Law = DependentInterfaceCompositionLaw.Model Key Ticket using (module Compose)
  module I = DependentInterface.Model Key Ticket using (Map; Family; Typed; pull; substitute; compose)

  module Hops {Γ Δ Θ Ξ} {s : G.Tel Γ} {u : G.Tel Δ} {v : G.Tel Θ} {z : G.Tel Ξ}
     (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (υ : L.Sub Θ Ξ)
     (f : S.SubFit s u σ) (g : S.SubFit u v τ) (h : S.SubFit v z υ) where
    module First = C.Chain {s = s} {u} {v} σ τ f g using (στ; fusion)
    module Last = C.Chain {s = s} {v} {z} First.στ υ (S.compose {T = s} {u} {v} f g) h using (direct; fusion)

    left = Maps.execute {s = s} {u} σ f
    middle = Maps.execute {s = u} {v} τ g
    right = Maps.execute {s = v} {z} υ h
    direct = Last.direct
    staged = I.compose (I.compose left middle) right

    abstract
      fusion : direct ≡ staged
      fusion = Last.fusion ∙ cong (λ m → I.compose m right) First.fusion

    module Call {a} (A : I.Family (Stores.store s) a) (t : I.Typed {Ω = Stores.store s} A) where
      result : I.Typed {Ω = Stores.store z} (I.pull staged A)
      result = I.substitute {A = I.pull middle (I.pull left A)} right
        (I.substitute {A = I.pull left A} middle (I.substitute {A = A} left t))

      abstract
        execute : PathP (λ i → I.Typed {Ω = Stores.store z} (I.pull (fusion i) A))
          (I.substitute {A = A} direct t) result
        execute = (λ i → I.substitute {A = A} (fusion i) t) ▷ sym (
          cong (I.substitute {A = I.pull (I.compose left middle) A} right)
            (Law.Compose.raw-compose left middle A t)
          ∙ Law.Compose.raw-compose (I.compose left middle) right A t)
