{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceTrackReflection where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod; isEquiv; invEq)
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Transport using (substInPathsL)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; isEquiv→isEmbedding; EmbeddingΣProp)
import PureLambdaNormal as L
import PureLambdaCompare as F
import DependentInterface
import DependentInterfaceNormalization
import DependentInterfaceTrackedConversion

module Model {ℓ} (K T : Type ℓ) where
  module I = DependentInterface.Model K T
  module D = I.D
  module N = DependentInterfaceNormalization.Model K T
  module Nat = DependentInterfaceTrackedConversion.Model K T

  module At {Γ Δ} (Ω : I.Context Γ) (Θ : I.Context Δ)
    (σ : L.Sub Γ Δ) (m : I.World Θ → I.World Ω) where

    Track : Type ℓ
    Track = (δ : I.World Θ) → Path (D.Env Γ) (D.subEnv σ (I.env Θ δ)) (I.env Ω (m δ))

    route : Track → I.Map Ω Θ
    route = I.map σ m

    -- The resident is an authored variable. Its displayed receipt identifies
    -- the returned value with the value named by the origin world.
    module Probe {a : L.Ty} (v : L.Var Γ a) where
      Diagonal : I.Family Ω a
      Diagonal γ x = I.env Ω γ v ≡ x

      module Source = N.At Ω Diagonal
      module Target = N.At Θ (λ δ → Diagonal (m δ))

      saved : Source.Raw
      saved = L.var v , λ _ → refl

      screenshot : Source.Normal
      screenshot = Source.normalize saved

      reopen : Track → Target.Normal
      reopen r = N.Substitution.normal-substitute (route r) Diagonal screenshot

      reversed : Track → Target.Proof (σ v)
      reversed r δ i = r δ (~ i) v

      read-track : (r : Track) → snd (I.substitute {A = Diagonal} (route r) saved) ≡ reversed r
      read-track r = funExt λ δ →
        let p = λ j → r δ j v
            q = sym (refl ∙ p)
        in substInPathsL q refl ∙ sym (lUnit q) ∙ cong sym (sym (lUnit p))

      -- Reopening a normalized screenshot goes through the actual
      -- substitution and its chosen track, even for function variables
      -- whose source normal form is an eta expansion.
      decode-reopen : (r : Track) → reopen r ≡ Target.normalize (σ v , reversed r)
      decode-reopen r = Nat.Tracked.substitute-square (route r) Diagonal saved ∙
        cong (λ h → Target.normalize (σ v , h)) (read-track r)

      NormalProof = Target.Proof (L.embed (L.nf (σ v)))
      readback = Target.witness-equivalence (σ v)

    -- A single environment track is exactly a family of paths in the
    -- reverse direction, one receipt for each variable at every target cut.
    reversed-receipts : Track ≃ ((a : L.Ty) (v : L.Var Γ a) → Probe.Target.Proof v (σ v))
    reversed-receipts = isoToEquiv (iso (λ r a v → Probe.reversed v r)
      (λ h δ i {a} v → h a v δ (~ i)) (λ _ → refl) (λ _ → refl))

    Observations : Type ℓ
    Observations = (a : L.Ty) (v : L.Var Γ a) → Probe.Target.Normal v

    observe : Track → Observations
    observe r a v = Probe.reopen v r

    Codes : Observations → Type
    Codes f = (a : L.Ty) (v : L.Var Γ a) → fst (f a v) ≡ L.nf (σ v)

    codes-prop : (f : Observations) → isProp (Codes f)
    codes-prop f = isPropΠ2 λ a v → F.nfSet _ _

    private
      -- A collection with the prescribed normal codes consists exactly
      -- of its higher evidence at those codes.
      pack : ((a : L.Ty) (v : L.Var Γ a) → Probe.NormalProof v) ≃ Σ Observations Codes
      pack = isoToEquiv (iso
        (λ h → (λ a v → L.nf (σ v) , h a v) , (λ _ _ → refl))
        (λ { (f , c) a v → subst (λ n → Probe.Target.Proof v (L.embed n)) (c a v) (snd (f a v)) })
        (λ { (f , c) i → (λ a v → c a v (~ i) ,
               subst-filler (λ n → Probe.Target.Proof v (L.embed n)) (c a v) (snd (f a v)) (~ i)) ,
               (λ a v j → c a v (~ i ∨ j)) })
        (λ h i a v → substRefl {B = λ n → Probe.Target.Proof v (L.embed n)}
          {x = L.nf (σ v)} (h a v) i))

      canonical = reversed-receipts ∙ₑ equivΠCod (λ a → equivΠCod (λ v → Probe.readback v)) ∙ₑ pack

      accepts : (r : Track) → Codes (observe r)
      accepts r a v = cong fst (Probe.decode-reopen v r)

      agreement : (r : Track) → (observe r , accepts r) ≡ fst canonical r
      agreement r = Σ≡Prop codes-prop (funExt λ a → funExt λ v → Probe.decode-reopen v r)

    -- The first coordinate is the concrete operation of reopening the
    -- normalized variable screens. Its image is characterized by their
    -- written normal codes. Every compatible collection of receipts
    -- reconstructs the entire tracked environment path.
    classification : Track ≃ Σ Observations Codes
    classification = (λ r → observe r , accepts r) ,
      subst isEquiv (funExt (λ r → sym (agreement r))) (snd canonical)

    observe-embedding : isEmbedding observe
    observe-embedding = isEmbedding-∘ (snd (EmbeddingΣProp codes-prop))
      (isEquiv→isEmbedding (snd classification))

    track-reflection : (r s : Track) → (r ≡ s) ≃ (observe r ≡ observe s)
    track-reflection r s = cong observe , observe-embedding r s

    -- One common agreement of the diagonal receipts suffices at every
    -- authored body, simultaneously for arbitrary higher evidence policies.
    agreement-suffices : ∀ {a} (A : I.Family Ω a) (n : N.At.Normal Ω A) (r s : Track) →
      observe r ≡ observe s →
      N.Substitution.normal-substitute (route r) A n ≡ N.Substitution.normal-substitute (route s) A n
    agreement-suffices A n r s eq = cong (λ q → N.Substitution.normal-substitute (route q) A n)
      (invEq (track-reflection r s) eq)
