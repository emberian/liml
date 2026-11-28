{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairWorlds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotationTraversal as Tr
import GenerativeEmbedding
import GenerativePairChart as Pair

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module E = GenerativeEmbedding.Model Key Ticket Answers using (module I; module D; El; worlds; EnvLine; sub-family)
  private module D = E.D
  private module I = E.I
  module Over {Γ : L.Ctx} {a b : L.Ty} (T : G.Tel Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b) where
    open Pair.Chart {Γ} {a} {b} using (Old; New; forward)
    open Pair.Chart.Over T A B using (source; target)
    OldWorld = I.World (E.worlds source)
    NewWorld = I.World (E.worlds target)

    -- The raw values and each of their displayed witnesses change places
    -- in the record. Neither witness is truncated or reconstructed by choice.
    pack : OldWorld → NewWorld
    pack ((γ , x , px) , y , py) = γ , (x , y) , px , py

    unpack : NewWorld → OldWorld
    unpack (γ , (x , y) , px , py) = (γ , x , px) , y , py

    world-equivalence : OldWorld ≃ NewWorld
    world-equivalence = isoToEquiv (iso pack unpack (λ _ → refl) (λ _ → refl))

    private
      θ : L.Sub Old New
      θ = Tr.erase forward
      before = I.env (E.worlds source)
      after = I.env (E.worlds target)

    coordinates : (γ : OldWorld) → E.EnvLine (D.subEnv θ (after (pack γ))) (before γ)
    coordinates γ L.vz = refl
    coordinates γ (L.vs L.vz) = refl
    coordinates γ (L.vs (L.vs v)) = refl

    evaluation : ∀ {c} (t : L.Term Old c) (γ : OldWorld) →
      D.eval (L.substT θ t) (after (pack γ)) ≡ D.eval t (before γ)
    evaluation t γ = D.substitution θ t (after (pack γ)) ∙ cong (D.eval t) (λ i v → coordinates γ v i)

    fiber : ∀ {c} (C : G.Ty Old c) (γ : OldWorld) (v : D.Val c) →
      E.El (G.subTy θ C) (after (pack γ)) v ≡ E.El C (before γ) v
    fiber C γ v = E.sub-family θ C (after (pack γ)) (before γ) (coordinates γ) v

    evidence : ∀ {c} (C : G.Ty Old c) (γ : OldWorld) (v : D.Val c) →
      E.El C (before γ) v → E.El (G.subTy θ C) (after (pack γ)) v
    evidence C γ v = transport (sym (fiber C γ v))

    -- External paths can move both the world and the arity value. The
    -- exact proof line is mapped pointwise through this same authored chart.
    evidence-line : ∀ {c} (C : G.Ty Old c) {γ δ : OldWorld} (clock : γ ≡ δ) {x y : D.Val c} (value : x ≡ y)
      {p : E.El C (before γ) x} {q : E.El C (before δ) y} →
      PathP (λ i → E.El C (before (clock i)) (value i)) p q →
      PathP (λ i → E.El (G.subTy θ C) (after (pack (clock i))) (value i)) (evidence C γ x p) (evidence C δ y q)
    evidence-line C clock value line i = evidence C (clock i) (value i) (line i)
