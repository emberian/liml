{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSubstitutionDispatch where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; retEq; secEq; equivΠCod; equivImplicitΠCod)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; ΣPath≃PathΣ)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeCutRealization
import DependentInterfaceCompositionLaw

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module C = GenerativeCutRealization.Model Key Ticket Answers
  module B = C.B
  module I = B.I
  module D = I.D
  module Law = DependentInterfaceCompositionLaw.Model Key Ticket

  Entries : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) → L.Sub Γ Δ → Type ℓ
  Entries {Γ} T Ω σ = (ω : I.World Ω) → ∀ {a} (v : L.Var Γ a) →
    B.family Ω (G.subTy σ (G.lookup T v)) ω (D.eval (σ v) (I.env Ω ω))

  -- Classify every tracked action with a fixed written substitution by
  -- assignments to its individual variable warrants at each receiving cut.
  fixed : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) (σ : L.Sub Γ Δ) →
    C.X.Tracked (B.worlds T) Ω σ ≃ Entries T Ω σ
  fixed T Ω σ = C.exact T Ω σ ∙ₑ equivΠCod (λ ω →
    invEquiv (C.dictionary T (D.subEnv σ (I.env Ω ω))) ∙ₑ
    equivImplicitΠCod (λ {a} → equivΠCod (λ (v : L.Var _ a) → invEquiv (pathToEquiv
      (B.sub-family σ (G.lookup T v) (I.env Ω ω) (D.subEnv σ (I.env Ω ω))
       (λ _ → refl) (D.eval (σ v) (I.env Ω ω)))))))

  Dispatch : ∀ {Γ Δ} → G.Tel Γ → I.Context Δ → Type ℓ
  Dispatch {Γ} {Δ} T Ω = Σ[ σ ∈ L.Sub Γ Δ ] Entries T Ω σ

  -- Allow the written substitution itself to vary. Pinning and unpinning
  -- code here retains its paths as well as the higher paths of each warrant.
  classify : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) →
    I.Map (B.worlds T) Ω ≃ Dispatch T Ω
  classify {Γ} {Δ} T Ω = isoToEquiv (iso pin (λ z → fst (snd z))
      (λ { (σ , m , p) i → (λ v → p i v) , m , (λ j v → p (i ∧ j) v) })
      (λ m → refl)) ∙ₑ Σ-cong-equiv-snd (fixed T Ω)
    where
    pin : I.Map (B.worlds T) Ω → Σ[ σ ∈ L.Sub Γ Δ ] C.X.Tracked (B.worlds T) Ω σ
    pin m = I.syntax-map m , m , refl

  -- A well-typed source substitution pays each semantic entry by evaluating
  -- its own derivation. The target telescope may have a different spine.
  authored : ∀ {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} {σ : L.Sub Γ Δ} →
    G.Valid U → S.SubFit T U σ → Dispatch T (B.worlds U)
  authored {T = T} {U} {σ} ok terms = σ , (λ ω v → fst (B.authored ok (terms v)) ω)

  realize : ∀ {Γ Δ} {T : G.Tel Γ} {Ω : I.Context Δ} → Dispatch T Ω → I.Map (B.worlds T) Ω
  realize {T = T} {Ω} = invEq (classify T Ω)

  written : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) (f : Dispatch T Ω) →
    Path (L.Sub Γ Δ) (I.syntax-map (realize {T = T} {Ω} f)) (fst f)
  written T Ω f i v = fst (secEq (classify T Ω) f i) v

  identity : ∀ {Γ} (T : G.Tel Γ) → Dispatch T (B.worlds T)
  identity T = fst (classify T (B.worlds T)) I.identity

  -- Composition executes the supplied warrant map and re-reads its
  -- individual entries at the receiving cut. This also covers dispatches
  -- supplied by an external host with no source typing derivation.
  route : ∀ {Γ Δ Ξ} {T : G.Tel Γ} {U : G.Tel Δ} {Ω : I.Context Ξ} →
    Dispatch T (B.worlds U) → Dispatch U Ω → Dispatch T Ω
  route {T = T} {U} {Ω} f g = fst (classify T Ω)
    (I.compose (realize {T = T} {B.worlds U} f) (realize {T = U} {Ω} g))

  route-realizes : ∀ {Γ Δ Ξ} {T : G.Tel Γ} {U : G.Tel Δ} {Ω : I.Context Ξ}
    (f : Dispatch T (B.worlds U)) (g : Dispatch U Ω) →
    realize {T = T} {Ω} (route {T = T} {U} {Ω} f g) ≡
      I.compose (realize {T = T} {B.worlds U} f) (realize {T = U} {Ω} g)
  route-realizes {T = T} {U} {Ω} f g = retEq (classify T Ω) _

  route-written : ∀ {Γ Δ Ξ} (T : G.Tel Γ) (U : G.Tel Δ) (Ω : I.Context Ξ)
    (f : Dispatch T (B.worlds U)) (g : Dispatch U Ω) →
    Path (L.Sub Γ Ξ) (fst (route {T = T} {U} {Ω} f g)) (λ v → L.substT (fst g) (fst f v))
  route-written T U Ω f g i v = L.substT (written U Ω g i) (written T (B.worlds U) f i v)

  left-unit : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) (f : Dispatch T Ω) →
    route {T = T} {T} {Ω} (identity T) f ≡ f
  left-unit T Ω f = cong (fst (classify T Ω))
    (cong (λ p → I.compose p (realize {T = T} {Ω} f)) (retEq (classify T (B.worlds T)) I.identity)
     ∙ Law.map-unit-left (realize {T = T} {Ω} f)) ∙ secEq (classify T Ω) f

  right-unit : ∀ {Γ Δ} (T : G.Tel Γ) (U : G.Tel Δ) (f : Dispatch T (B.worlds U)) →
    route {T = T} {U} {B.worlds U} f (identity U) ≡ f
  right-unit T U f = cong (fst (classify T (B.worlds U)))
    (cong (I.compose (realize {T = T} {B.worlds U} f)) (retEq (classify U (B.worlds U)) I.identity)
     ∙ Law.map-unit-right (realize {T = T} {B.worlds U} f)) ∙ secEq (classify T (B.worlds U)) f

  associative : ∀ {Γ Δ Ξ Υ} (T : G.Tel Γ) (U : G.Tel Δ) (V : G.Tel Ξ) (Ω : I.Context Υ)
    (f : Dispatch T (B.worlds U)) (g : Dispatch U (B.worlds V)) (h : Dispatch V Ω) →
    route {T = T} {V} {Ω} (route {T = T} {U} {B.worlds V} f g) h ≡
      route {T = T} {U} {Ω} f (route {T = U} {V} {Ω} g h)
  associative T U V Ω f g h = cong (fst (classify T Ω))
    (cong (λ p → I.compose p H) (route-realizes {T = T} {U} {B.worlds V} f g)
    ∙ Law.map-assoc F G′ H
    ∙ cong (I.compose F) (sym (route-realizes {T = U} {V} {Ω} g h)))
    where
    F = realize {T = T} {B.worlds U} f
    G′ = realize {T = U} {B.worlds V} g
    H = realize {T = V} {Ω} h

  -- Completely agreeing as tracked maps includes an equality of written
  -- substitutions and the dependent equality of the actual entry receipts
  -- over it. Both the entries and these comparisons may have higher paths.
  comparison : ∀ {Γ Δ} (T : G.Tel Γ) (Ω : I.Context Δ) (f g : Dispatch T Ω) →
    (Σ[ p ∈ Path (L.Sub Γ Δ) (fst f) (fst g) ] PathP (λ i → Entries T Ω (p i)) (snd f) (snd g))
      ≃ (realize {T = T} {Ω} f ≡ realize {T = T} {Ω} g)
  comparison T Ω f g = ΣPath≃PathΣ ∙ₑ congEquiv (invEquiv (classify T Ω))
