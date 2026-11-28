{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCutRealization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; idEquiv; equivΠCod; equivImplicitΠCod; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrΣ; isContr→isContrPath)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; ≃-×)
open import Cubical.Data.Unit using (Unit*; isContrUnit*; isContr→≃Unit*)
import GenerativeTelescope as G
import GenerativeEmbedding
import ExternalCutRealization
import PureLambdaSyntax as L

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module I = B.I
  module D = I.D
  module X = ExternalCutRealization.Model K T

  -- The observed raw prefix supplies all of the binder's value inputs.
  -- The loader must supply each binder's evidence at those actual inputs.
  Due : ∀ {Γ} → G.Tel Γ → D.Env Γ → Type ℓ
  Due G.root δ = Unit*
  Due (G.snoc s A) δ = Due s (X.tail δ) × B.El A (X.tail δ) (δ L.vz)

  private
    empty-env : isContr (D.Env L.∅)
    empty-env .fst ()
    empty-env .snd δ i ()

  pay : ∀ {Γ} (s : G.Tel Γ) (δ : D.Env Γ) →
    fiber {B = D.Env Γ} (I.env (B.worlds s)) δ ≃ Due s δ
  pay G.root δ = isContr→≃Unit* (isContrΣ isContrUnit* (λ _ → isContr→isContrPath empty-env _ δ))
  pay (G.snoc s A) δ = X.extend-realizers (B.worlds s) (B.family (B.worlds s) A) δ
    ∙ₑ Σ-cong-equiv-snd (λ prefix → pathToEquiv (λ i → B.El A (snd prefix i) (δ L.vz)))
    ∙ₑ Σ-cong-equiv-fst {B = λ _ → B.El A (X.tail δ) (δ L.vz)} (pay s (X.tail δ))

  -- The left side includes the world map, its tracks and the proof
  -- that its written code is σ. Distinct pinned world maps can have
  -- distinct tracks even when their underlying written programs coincide.
  exact : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    X.Tracked (B.worlds s) Ω σ ≃ ((ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω)))
  exact s Ω σ = X.realizations (B.worlds s) Ω σ ∙ₑ equivΠCod (λ ω → pay s (D.subEnv σ (I.env Ω ω)))

  instantiate : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    ((ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω))) → I.Map (B.worlds s) Ω
  instantiate s Ω σ supplied = X.realize {U = B.worlds s} {Ω = Ω} {σ = σ}
    (λ ω → invEq (pay s (D.subEnv σ (I.env Ω ω))) (supplied ω))

  written : ∀ {Γ Δ} (s : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ)
    (supplied : (ω : I.World Ω) → Due s (D.subEnv σ (I.env Ω ω))) →
    Path (L.Sub Γ Δ) (I.syntax-map (instantiate s Ω σ supplied)) σ
  written s Ω σ supplied = refl

  -- A receiver can also give a dictionary indexed by actual variable
  -- positions. At each lookup the type code contains all the weakenings
  -- introduced since that position was bound.
  ByVariable : ∀ {Γ} → G.Tel Γ → D.Env Γ → Type ℓ
  ByVariable {Γ} s δ = ∀ {a} (v : L.Var Γ a) → B.El (G.lookup s v) δ (δ v)

  module Last {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a) (δ : D.Env (Γ L.▻ a)) where
    private
      Slots = ByVariable (G.snoc s A) δ
      Older = ∀ {b} (v : L.Var Γ b) → B.El (G.wkTy (G.lookup s v)) δ (δ (L.vs v))
      Newest = B.El (G.wkTy A) δ (δ L.vz)

      cons : Older × Newest → Slots
      cons (o , h) L.vz = h
      cons (o , h) (L.vs v) = o v

      split : Slots → Older × Newest
      split h = (λ v → h (L.vs v)) , h L.vz

      read-again : (h : Slots) → Path Slots (cons (split h)) h
      read-again h i L.vz = h L.vz
      read-again h i (L.vs v) = h (L.vs v)

      strip : ∀ {b} (C : G.Ty Γ b) (x : D.Val b) → B.El (G.wkTy C) δ x ≃ B.El C (X.tail δ) x
      strip C x = pathToEquiv (B.ren-family L.wk C δ (X.tail δ) (λ _ → refl) x)

    fields : ByVariable (G.snoc s A) δ ≃ (ByVariable s (X.tail δ) × B.El A (X.tail δ) (δ L.vz))
    fields = isoToEquiv (iso split cons (λ _ → refl) read-again)
      ∙ₑ ≃-× (equivImplicitΠCod (λ {b} → equivΠCod (λ (v : L.Var Γ b) → strip (G.lookup s v) _)))
              (strip A _)

  dictionary : ∀ {Γ} (s : G.Tel Γ) (δ : D.Env Γ) → ByVariable s δ ≃ Due s δ
  dictionary G.root δ = isContr→≃Unit* unique
    where
    unique : isContr (ByVariable G.root δ)
    unique .fst ()
    unique .snd h i ()
  dictionary (G.snoc s A) δ = Last.fields s A δ ∙ₑ ≃-× (dictionary s (X.tail δ)) (idEquiv _)

  -- Evaluate a written term at the raw receiving environment after
  -- supplying its telescope. The last transport specializes both the
  -- proof family and the evaluated arity term along the retained route.
  run : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} →
    G.Valid s → G.Has s A t → (δ : D.Env Γ) → Due s δ → B.El A δ (D.eval t δ)
  run {Γ} {s = s} {A} {t} valid typed δ supplied =
    subst (λ (ρ : D.Env Γ) → B.El A ρ (D.eval t ρ)) (snd selected)
      (fst (B.authored valid typed) (fst selected))
    where selected = invEq (pay s δ) supplied
