{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceCompositionLaw where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import Cubical.Foundations.GroupoidLaws using (symDistr; assoc; rUnit; lUnit)
open import Cubical.Foundations.Transport using (substComposite)
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaFullCoherence
import DependentInterface
import DependentInterfaceNormalization
import DependentInterfaceGeneratedConversion
import DependentInterfaceTrackedConversion

module Model {ℓ} (K T : Type ℓ) where
  module I = DependentInterface.Model K T
  module D = I.D
  module F = PureLambdaFullCoherence.Model K T
  module G = F.G
  module C = F.C
  module N = DependentInterfaceNormalization.Model K T
  module Natural = DependentInterfaceTrackedConversion.Model K T
  module Authored = DependentInterfaceGeneratedConversion.Model K T

  -- A displayed derivation for the environment track determines a lift of
  -- the *particular* value route used by the implementation of substitute.
  module LiftTrack {w : C.World} {Γ Δ} (σ : L.Sub Γ Δ) {δ : D.Env Δ} {γ : D.Env Γ}
    (r : Path (D.Env Γ) (D.subEnv σ δ) γ) (η : G.Env⁺ w δ) where

    Along : G.Env⁺ w γ → Type ℓ
    Along ξ = ∀ {a} (v : L.Var Γ a) →
      PathP (λ i → G.P w a (r i v)) (G.eval⁺ (σ v) η) (ξ v)

    carried : G.Env⁺ w γ
    carried {a} v = subst (G.P w a) (λ i → r i v) (G.eval⁺ (σ v) η)

    carrying : Along carried
    carrying {a} v = subst-filler (G.P w a) (λ i → r i v) (G.eval⁺ (σ v) η)

    value : ∀ {a} (t : L.Term Γ a) {ξ : G.Env⁺ w γ} → Along ξ →
      PathP (λ i → G.P w a ((D.substitution σ t δ ∙ cong (D.eval t) r) i))
        (G.eval⁺ (L.substT σ t) η) (G.eval⁺ t ξ)
    value {a} t h = compPathP' {B = G.P w a} (G.sub⁺ σ t η)
      (λ i → G.eval⁺ t (λ v → h v i))

  module Compose {Γ Δ Ξ} {Ω : I.Context Γ} {Θ : I.Context Δ} {Φ : I.Context Ξ}
    (θ : I.Map Ω Θ) (τ : I.Map Θ Φ) where

    private
      σ = I.syntax-map θ
      ρ = I.syntax-map τ

    -- Work at each individual receiving cut. Its variable names give one
    -- chart throughout. The next cut's variable evidence is obtained by
    -- following the actual track supplied with the incoming map.
    module Cut (z : I.World Φ) where
      private
        ε = I.env Φ z
        w : C.World
        w = Ξ , ε
        η = F.context ε
        module Q = LiftTrack ρ (I.tracks τ z) η
        module P = LiftTrack σ (I.tracks θ (I.on τ z)) Q.carried
        module R = LiftTrack (I.syntax-map (I.compose θ τ)) (I.tracks (I.compose θ τ) z) η

        -- compose constructs one path per free variable. End each of its
        -- component lifts at exactly the evidence reached by the two legs.
        fused-track : R.Along P.carried
        fused-track {a} v = compPathP' {B = G.P w a}
          (Q.value (σ v) Q.carrying) (P.carrying v)

      value-square : ∀ {a} (t : L.Term Γ a) →
        Square (I.value-sub τ (L.substT σ t) z ∙ I.value-sub θ t (I.on τ z))
          (I.value-sub (I.compose θ τ) t z)
          (cong (λ u → D.eval u ε) (St.subst-comp σ ρ t)) refl
      value-square {a} t i j = fst (sq i j)
        where
        staged = compPathP' {B = G.P w a}
          (Q.value (L.substT σ t) Q.carrying) (P.value t P.carrying)
        fused = R.value t fused-track
        sq = isSet→SquareP (λ _ _ → F.graphSet w a)
          (λ j → (I.value-sub τ (L.substT σ t) z ∙ I.value-sub θ t (I.on τ z)) j ,
            F.reify a (staged j))
          (λ j → I.value-sub (I.compose θ τ) t z j , F.reify a (fused j))
          (λ i → F.graphedTerm (St.subst-comp σ ρ t i) ε)
          refl

    -- Compare complete raw packages along the usual syntactic substitution
    -- law, including witnesses in arbitrary higher fibers.
    raw-compose : ∀ {a} (A : I.Family Ω a) (x : I.Typed {Ω = Ω} A) →
      I.substitute {A = I.pull θ A} τ (I.substitute {A = A} θ x) ≡
      I.substitute {A = A} (I.compose θ τ) x
    raw-compose {a} A (t , h) i = St.subst-comp σ ρ t i , λ z → witness z i
      where
      witness : (z : I.World Φ) →
        let B = A (I.on θ (I.on τ z))
            p = I.value-sub τ (L.substT σ t) z
            q = I.value-sub θ t (I.on τ z)
            v = h (I.on θ (I.on τ z))
        in PathP (λ i → B (D.eval (St.subst-comp σ ρ t i) (I.env Φ z)))
             (subst B (sym p) (subst B (sym q) v))
             (subst B (sym (I.value-sub (I.compose θ τ) t z)) v)
      witness z = subst (λ u → PathP (λ i → B (D.eval (St.subst-comp σ ρ t i) (I.env Φ z)))
        u (subst B (sym (I.value-sub (I.compose θ τ) t z)) v))
        ((cong (λ k → subst B k v) (symDistr p q)) ∙ substComposite B (sym q) (sym p) v)
        (λ i → subst B (sym (Cut.value-square z t i)) v)
        where
        B = A (I.on θ (I.on τ z))
        p = I.value-sub τ (L.substT σ t) z
        q = I.value-sub θ t (I.on τ z)
        v = h (I.on θ (I.on τ z))

    module Normal {a} (A : I.Family Ω a) where
      module First = N.Substitution θ A
      module Second = N.Substitution τ (I.pull θ A)
      module Fused = N.Substitution (I.compose θ τ) A

      normal-compose : (n : First.O.Normal) →
        Second.normal-substitute (First.normal-substitute n) ≡ Fused.normal-substitute n
      normal-compose n = Natural.Tracked.substitute-square τ (I.pull θ A)
        (I.substitute {A = A} θ (First.O.emit n))
        ∙ cong Fused.B.normalize (raw-compose A (First.O.emit n))

  -- The associator identifies the maps themselves. Its projection to each
  -- written variable is syntactic substitution associativity; the track
  -- field gives the homotopy between its two routes through three cuts.
  map-assoc : ∀ {Γ Δ Ξ Υ} {Ω : I.Context Γ} {Θ : I.Context Δ} {Φ : I.Context Ξ} {Ψ : I.Context Υ}
    (θ : I.Map Ω Θ) (τ : I.Map Θ Φ) (υ : I.Map Φ Ψ) →
    I.compose (I.compose θ τ) υ ≡ I.compose θ (I.compose τ υ)
  map-assoc {Ω = Ω} {Ψ = Ψ} θ τ υ i =
    I.map (λ v → expr v i) (λ z → I.on θ (I.on τ (I.on υ z))) (λ z j v → track z v i j)
    where
    expr = λ {a} (v : L.Var _ a) → St.subst-comp (I.syntax-map τ) (I.syntax-map υ) (I.syntax-map θ v)
    track : (z : I.World Ψ) {a : L.Ty} (v : L.Var _ a) →
      let ε = I.env Ψ z
          γ = I.env Ω (I.on θ (I.on τ (I.on υ z)))
      in PathP (λ i → D.eval (expr v i) ε ≡ γ v)
        (λ j → I.tracks (I.compose (I.compose θ τ) υ) z j v)
        (λ j → I.tracks (I.compose θ (I.compose τ υ)) z j v)
    track z v = subst (λ l → PathP (λ i → D.eval (expr v i) (I.env Ψ z) ≡ γ v) l (s ∙ r))
      (sym (assoc p q r)) (λ i → Compose.Cut.value-square τ υ z t i ∙ r)
      where
      γ = I.env Ω (I.on θ (I.on τ (I.on υ z)))
      t = I.syntax-map θ v
      p = I.value-sub υ (L.substT (I.syntax-map τ) t) z
      q = I.value-sub τ t (I.on υ z)
      r = λ j → I.tracks θ (I.on τ (I.on υ z)) j v
      s = I.value-sub (I.compose τ υ) t z

  map-unit-left : ∀ {Γ Δ} {Ω : I.Context Γ} {Θ : I.Context Δ} (θ : I.Map Ω Θ) →
    I.compose I.identity θ ≡ θ
  map-unit-left θ i = I.map (I.syntax-map θ) (I.on θ) (λ z j v →
    (sym (rUnit (refl ∙ (λ k → I.tracks θ z k v))) ∙ sym (lUnit (λ k → I.tracks θ z k v))) i j)

  map-unit-right : ∀ {Γ Δ} {Ω : I.Context Γ} {Θ : I.Context Δ} (θ : I.Map Ω Θ) →
    I.compose θ I.identity ≡ θ
  map-unit-right {Ω = Ω} {Θ = Θ} θ i =
    I.map (λ v → St.subst-id (I.syntax-map θ v) i) (I.on θ) (λ z j v → track z v i j)
    where
    track : (z : I.World Θ) {a : L.Ty} (v : L.Var _ a) →
      let t = I.syntax-map θ v
      in PathP (λ i → D.eval (St.subst-id t i) (I.env Θ z) ≡ I.env Ω (I.on θ z) v)
        (λ j → I.tracks (I.compose θ I.identity) z j v) (λ j → I.tracks θ z j v)
    track z v =
      subst (λ u → PathP line u r) (cong (_∙ r) (sym (Authored.identity-value {Ω = Θ} t z)))
        (subst (PathP line (c ∙ r)) (sym (lUnit r)) (λ i → (λ j → c (i ∨ j)) ∙ r))
      where
      t = I.syntax-map θ v
      c = cong (λ u → D.eval u (I.env Θ z)) (St.subst-id t)
      r = λ j → I.tracks θ z j v
      line = λ i → c i ≡ I.env Ω (I.on θ z) v
