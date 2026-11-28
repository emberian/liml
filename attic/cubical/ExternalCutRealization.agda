{-# OPTIONS --cubical --safe --guardedness #-}
module ExternalCutRealization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; equivΠCod; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
import DependentInterface
import DependentInterfaceNormalization
import DependentInterfaceTrackedConversion

module Model {ℓ} (K T : Type ℓ) where
  module I = DependentInterface.Model K T
  module D = I.D
  module N = DependentInterfaceNormalization.Model K T
  module C = DependentInterfaceTrackedConversion.Model K T

  -- U is the source the program expects. Ω is the cut loading its code.
  -- Fix the written substitution, retaining the proof that it is the one used.
  Tracked : ∀ {Γ Δ} → I.Context Γ → I.Context Δ → L.Sub Γ Δ → Type ℓ
  Tracked {Γ} {Δ} U Ω σ = fiber {B = L.Sub Γ Δ} (λ m {a} → I.syntax-map {Ω = U} {Ψ = Ω} m {a}) σ

  AtCut : ∀ {Γ Δ} → I.Context Γ → I.Context Δ → L.Sub Γ Δ → Type ℓ
  AtCut {Γ} U Ω σ = (ω : I.World Ω) → fiber {B = D.Env Γ} (I.env U) (D.subEnv σ (I.env Ω ω))

  realize : ∀ {Γ Δ} {U : I.Context Γ} {Ω : I.Context Δ} {σ : L.Sub Γ Δ} →
    AtCut U Ω σ → I.Map U Ω
  realize {σ = σ} h = I.map σ (λ ω → fst (h ω)) (λ ω → sym (snd (h ω)))

  realizations : ∀ {Γ Δ} (U : I.Context Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    Tracked U Ω σ ≃ AtCut U Ω σ
  realizations {Γ} {Δ} U Ω σ = Σ-cong-equiv-fst {B = λ (d : Σ (L.Sub Γ Δ) Actions) → Path (L.Sub Γ Δ) (fst d) σ} split
    ∙ₑ invEquiv (fiberProjEquiv (L.Sub Γ Δ) Actions σ)
    ∙ₑ isoToEquiv (iso (λ d ω → fst d ω , sym (snd d ω))
      (λ h → (λ ω → fst (h ω)) , (λ ω → sym (snd (h ω)))) (λ _ → refl) (λ _ → refl))
    where
    Actions : L.Sub Γ Δ → Type ℓ
    Actions ρ = Σ[ m ∈ (I.World Ω → I.World U) ]
      ((ω : I.World Ω) → Path (D.Env Γ) (D.subEnv ρ (I.env Ω ω)) (I.env U (m ω)))
    split : I.Map U Ω ≃ Σ (L.Sub Γ Δ) Actions
    split = isoToEquiv (iso take build (λ _ → refl) (λ _ → refl))
      where
      take : I.Map U Ω → Σ (L.Sub Γ Δ) Actions
      take q = (λ v → I.syntax-map q v) , I.on q , I.tracks q
      build : Σ (L.Sub Γ Δ) Actions → I.Map U Ω
      build d = I.map (λ v → fst d v) (fst (snd d)) (snd (snd d))

  tail : ∀ {Γ a} → D.Env (Γ L.▻ a) → D.Env Γ
  tail δ v = δ (L.vs v)

  -- Holding the chosen world map fixed changes the answer. Two maps
  -- with the same bindings may still differ by their environment paths.
  module Pin {Γ Δ} (U : I.Context Γ) (Ω : I.Context Δ) where
    Binding = L.Sub Γ Δ × (I.World Ω → I.World U)

    binding : I.Map U Ω → Binding
    binding q = (λ v → I.syntax-map q v) , I.on q

    Tracks : Binding → Type ℓ
    Tracks (σ , m) = (ω : I.World Ω) → Path (D.Env Γ) (D.subEnv σ (I.env Ω ω)) (I.env U (m ω))

    private
      split : I.Map U Ω ≃ Σ Binding Tracks
      split = isoToEquiv (iso (λ q → binding q , I.tracks q)
        (λ d → I.map (λ v → fst (fst d) v) (snd (fst d)) (snd d)) (λ _ → refl) (λ _ → refl))

    exact : (b : Binding) → fiber binding b ≃ Tracks b
    exact b = Σ-cong-equiv-fst {B = λ d → fst d ≡ b} split
      ∙ₑ invEquiv (fiberProjEquiv Binding Tracks b)

  -- The last supplied value may travel on a nonconstant path. Paying
  -- the new binder transports its warrant along precisely that path.
  extend-realizers : ∀ {Γ a} (U : I.Context Γ) (A : I.Family U a) (δ : D.Env (Γ L.▻ a)) →
    fiber {B = D.Env (Γ L.▻ a)} (I.env (I.extend U A)) δ ≃ (Σ[ prefix ∈ fiber {B = D.Env Γ} (I.env U) (tail δ) ] A (fst prefix) (δ L.vz))
  extend-realizers {Γ} {a} U A δ = isoToEquiv (iso split join right left)
    ∙ₑ Σ-cong-equiv-snd (λ prefix → invEquiv (fiberProjEquiv (D.Val a) (A (fst prefix)) (δ L.vz)))
    where
    Raw = fiber {B = D.Env (Γ L.▻ a)} (I.env (I.extend U A)) δ
    Fields = Σ[ prefix ∈ fiber {B = D.Env Γ} (I.env U) (tail δ) ] fiber (fst {B = A (fst prefix)}) (δ L.vz)

    split : Raw → Fields
    split ((w , x , h) , p) = (w , (λ i v → p i (L.vs v))) , (x , h) , (λ i → p i L.vz)

    merge : ∀ {w x} → Path (D.Env Γ) (I.env U w) (tail δ) → x ≡ δ L.vz →
      ∀ {b} (v : L.Var (Γ L.▻ a) b) → D.extend (I.env U w) x v ≡ δ v
    merge t l L.vz = l
    merge t l (L.vs v) i = t i v

    join : Fields → Raw
    join ((w , t) , (x , h) , l) = (w , x , h) , λ i v → merge {w = w} t l v i

    right : (z : Fields) → split (join z) ≡ z
    right _ = refl

    at-var : ∀ {w x} (p : Path (D.Env _) (D.extend (I.env U w) x) δ)
      {b} (v : L.Var (Γ L.▻ a) b) →
      merge {w = w} (λ i u → p i (L.vs u)) (λ i → p i L.vz) v ≡ (λ i → p i v)
    at-var p L.vz = refl
    at-var p (L.vs v) = refl

    left : (z : Raw) → join (split z) ≡ z
    left ((w , x , h) , p) i = (w , x , h) , (λ j v → at-var {w = w} p v i j)

  -- This equality is about the whole package, including evidence above
  -- the actual run. Its source syntax can be loaded after all binders pay.
  module Load {Γ Δ a} {U : I.Context Γ} {Ω : I.Context Δ} {σ : L.Sub Γ Δ}
    (h : AtCut U Ω σ) (A : I.Family U a) where
    θ : I.Map U Ω
    θ = realize {U = U} {Ω = Ω} {σ = σ} h
    module Action = N.Substitution θ A

    normal : Action.O.Normal → Action.B.Normal
    normal = Action.normal-substitute

    source : (x : Action.O.Raw) →
      normal (Action.O.normalize x) ≡ Action.B.normalize (I.substitute {A = A} θ x)
    source = C.Tracked.substitute-square θ A
