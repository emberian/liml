{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCellularSignature where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; equivΠCod; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-Π-≃; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; rec)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedCellularSignature as Surface
import CellularSignatureGrowth as Growth
import ResidentUniverse

module Language {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Base = Surface.Language Atom Edge
  module L = Base.L

  -- A patch sees exactly the published vertex and step sorts. Its own
  -- relation parameters and all four expressions are reflected syntax.
  record Patch {Γ} (d : Base.Declaration Γ) : Type ℓ where
    constructor faces
    private module D = Base.Declaration d
    field
      sort : L.Ty (Γ L.▻ D.vertices)
    Side = L.Tm ((Γ L.▻ D.vertices) L.▻ sort) (L.pull D.steps L.weaken)
    field
      south north west east : Side

  data Stage {Γ} (d : Base.Declaration Γ) : Type ℓ where
    start : Stage d
    attach : Stage d → Patch d → Stage d

  Code : L.Con → Type ℓ
  Code Δ = Σ[ c ∈ Base.Code Δ ] Stage (Base.declaration c)

  pull : ∀ {Γ Δ} → L.Sub Δ Γ → Code Γ → Code Δ
  pull σ (c , stage) = Base.pull σ c , stage

  pull-id : ∀ {Γ} (c : Code Γ) → pull L.ident c ≡ c
  pull-id (Base.seal d ρ , stage) i = Base.seal d (L.sub-idʳ ρ i) , stage

  pull-compose : ∀ {Γ Δ Θ} (σ : L.Sub Δ Γ) (τ : L.Sub Θ Δ) (c : Code Γ) →
    pull τ (pull σ c) ≡ pull (L.comp σ τ) c
  pull-compose σ τ (Base.seal d ρ , stage) i = Base.seal d (L.sub-assoc ρ σ τ i) , stage

  module Model (X : Type ℓ) (F : X → Type ℓ) (policy : X → X → X)
    (atm : Atom → X) (edge : ∀ a b → Edge a b → atm a ≡ atm b) where
    module B = Base.Model X F policy atm edge
    module M = B.M

    record Relations (G : Type ℓ) : Type (ℓ-suc ℓ) where
      constructor squares
      field R : Type ℓ
            s n w e : R → G

    module Interpret {Γ} (d : Base.Declaration Γ) (γ : M.Env Γ) where
      module V = B.At (Base.publish d) γ

      module Over (v : V.Vertex) where
        module O = V.Fiber v
        module D = Base.Declaration V.d
        patch : Patch V.d → Relations O.Step
        patch p = squares (M.El P.sort (V.γ , v)) (side P.south) (side P.north)
          (side P.west) (side P.east)
          where
          module P = Patch p
          side : P.Side → M.El P.sort (V.γ , v) → O.Step
          side t r = M.val t ((V.γ , v) , r)

        boundaries : Stage V.d → Relations O.Step
        boundaries start = squares O.Face (O.side D.south) (O.side D.north) (O.side D.west) (O.side D.east)
        boundaries (attach a p) = squares (Q.R ⊎ P.R) (rec Q.s P.s) (rec Q.n P.n) (rec Q.w P.w) (rec Q.e P.e)
          where
          module Q = Relations (boundaries a)
          module P = Relations (patch p)

        module Build (a : Stage V.d) where
          module Q = Relations (boundaries a)
          open Surface.Cells O.Step Q.R Q.s Q.n Q.w Q.e public

        module Grow (a : Stage V.d) (p : Patch V.d) where
          private module Q = Relations (boundaries a)
          private module P = Relations (patch p)
          open Growth.Attach O.Step Q.R P.R Q.s Q.n Q.w Q.e P.s P.n P.w P.e public

      Total : Stage V.d → Type ℓ
      Total a = Σ V.Vertex (λ v → Over.Build.Space v a)

      module Change (a : Stage V.d) (p : Patch V.d) where
        include : Total a → Total (attach a p)
        include (v , z) = v , Over.Grow.include v a p z

        module For {j} (P : Total (attach a p) → Type j) where
          module Local (v : V.Vertex) = Over.Grow.At v a p (λ z → P (v , z))
          Saved = (z : Total a) → P (include z)
          Section = (z : Total (attach a p)) → P z
          restrict : Section → Saved
          restrict h z = h (include z)
          Repairs : Saved → Type _
          Repairs h = (v : V.Vertex) → Local.Repairs v (λ z → h (v , z))

          all-sections : Section ≃ Σ Saved Repairs
          all-sections = isoToEquiv (iso (λ h v z → h (v , z)) (λ h z → h (fst z) (snd z))
            (λ _ → refl) (λ _ → refl))
            ∙ₑ equivΠCod Local.all-sections ∙ₑ Σ-Π-≃
            ∙ₑ isoToEquiv (iso (λ q → (λ z → fst q (fst z) (snd z)) , snd q)
              (λ q → (λ v z → fst q (v , z)) , snd q) (λ _ → refl) (λ _ → refl))

          obligations : (h : Saved) → fiber restrict h ≃ Repairs h
          obligations h = Σ-cong-equiv-fst {B = λ q → fst q ≡ h} all-sections
            ∙ₑ invEquiv (fiberProjEquiv Saved Repairs h)

    module At {Δ} (c : Base.Code Δ) (δ : M.Env Δ) where
      open Interpret (Base.declaration c) (M.env (Base.arguments c) δ) public

    Fiber : ∀ {Δ} → Code Δ → M.Env Δ → Type ℓ
    Fiber (c , a) δ = At.Total c δ a

    base-change : ∀ {Γ Δ} (σ : L.Sub Δ Γ) (c : Code Γ) (δ : M.Env Δ) →
      Fiber (pull σ c) δ ≡ Fiber c (M.env σ δ)
    base-change σ (Base.seal d ρ , a) δ = refl

    -- The existing two-request resident first reads a code, then asks for
    -- an inhabitant of precisely the decoded code. Any published stage,
    -- including a staged extension, is an available first reply.
    module Installed {Δ} (δ : M.Env Δ) where
      module R = ResidentUniverse.Hierarchy (Code Δ) (λ c → Fiber c δ)

      name : Code Δ → R.U₀.Code
      name = R.U₀.ground

      run : (authority : R.U₀.Code) (c : Code Δ) → Fiber c δ → R.M.Run R.fetch (R.load authority)
      run authority c z = name c , lift z , tt*

      arrives : (authority : R.U₀.Code) (c : Code Δ) (z : Fiber c δ) →
        R.M.stop R.fetch (R.load authority) (run authority c z) ≡ R.small (name c)
      arrives authority c z = refl

      returns : (authority : R.U₀.Code) (c : Code Δ) (z : Fiber c δ) →
        lower (R.M.result R.fetch (R.load authority) (run authority c z)) ≡ z
      returns authority c z = refl
