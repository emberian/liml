{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedSpecialization where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeRequestSource as Source
import GenerativeRequestSubstitution as Written
import GenerativeGroundSelectors as Q
import GenerativeEmbedding as Env
import GenerativeWarrants as Warrants
import GenerativeVariableWarrants as Variable
import GenerativeSubstitutionPaths as Paths
import GenerativeWarrantStructural as Law
import GenerativeReflectedAdequacy as Verified
import GenerativeReflectedRequest as Code
import GenerativeReflectedWorlds as Worlds

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module E = Env.Model K Ticket Answers using (module D; EnvLine; variables)
  private module W = Warrants.Model K Ticket Answers using (evalW; WEnv; read-term; read-vars)
  private module Vars = Variable.Model K Ticket Answers using (sub-paid)
  private module Structural = Law.Model K Ticket Answers using (substW)
  private module Chart = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module M; native; raw; Receipt)
  private module A = Verified.Model Atom Edge K Ticket Answers policy point edge using (Total; native; module At)
  private module C = Code.For Atom Edge using (Request; compile)

  -- A higher captured cut is supplied by an arbitrary authored
  -- substitution. Source arguments may be functions and dependent pairs.
  -- Only the final receiving cut used by the reflected compiler is ground.
  module Install {Γ Δ : L.Ctx} (T : G.Tel Γ) (U : G.Tel Δ) (σ : L.Sub Γ Δ)
    (fit : S.SubFit T U σ) (V : G.Valid U) (γ : Chart.native U) where
    private module P = Paths.Model.Action K Ticket Answers {s = T} {r = U} σ fit using (install; payment; module Cut)
    δ = Chart.raw U γ
    η = W.read-vars {s = U} (E.variables V) γ
    installed = P.install δ η
    automatic = P.payment δ η

    module Track (ρ : E.D.Env Γ) (ξ : W.WEnv T ρ) (clock : E.EnvLine (E.D.subEnv σ δ) ρ)
      (moves : Vars.sub-paid {s = T} {u = U} σ fit {δ} η {ρ} ξ clock) where
      private module Read = P.Cut δ η ρ ξ clock using (value)

      original : ∀ {k u} → G.Has T (G.reply k) u → A.Total
      original {k} {u} d = E.D.eval k ρ , E.D.eval u ρ , W.evalW d ρ ξ

      abstract
        compare : ∀ {k u} (d : G.Has T (G.reply k) u) →
          A.native V (S.substituteHas {T = T} {U = U} {θ = σ} fit d) γ ≡ original d
        compare {k} {u} d = cong (λ p → E.D.eval (L.substT σ k) δ , E.D.eval (L.substT σ u) δ , p)
          (W.read-term (S.substituteHas {T = T} {U = U} {θ = σ} fit d) (E.variables V) γ) ∙
          λ i → Read.value k i , Read.value u i , Structural.substW σ fit d δ η ρ ξ clock moves i

    module Paid = Track (E.D.subEnv σ δ) installed (λ _ → refl) automatic

  module At {Γ Δ : L.Ctx} (T : G.Tel Γ) (U : G.Tel Δ) (σ : L.Sub Γ Δ) (fit : S.SubFit T U σ)
    (g : Q.Ground Δ) (V : G.Valid U) (r : Source.Request T) (γ : Chart.native U) where
    private module S₀ = Source.Request r
    specialized = Written.substitute {T = T} {U = U} σ fit r
    private module S₁ = Source.Request specialized
    compiled = C.compile g V specialized
    private module F = C.Request compiled using (key; warrant; callback; destination)
    private module M = A.At g V specialized γ using (δ; warrant; arriving; restore; returned; callback)
    module Base = Install T U σ fit V γ

    -- The old programs can run at any independently supplied clock if
    -- their own slot receipts pay for that clock at the receiving vat.
    module Clock (ρ : E.D.Env Γ) (ξ : W.WEnv T ρ) (h : E.EnvLine (E.D.subEnv σ Base.δ) ρ)
      (p : Vars.sub-paid {s = T} {u = U} σ fit {Base.δ} Base.η {ρ} ξ h) where
      private module Old = Base.Track ρ ξ h p
      warrant : Old.original S₀.permit-typed ≡ (Chart.M.val-key F.key M.δ , Chart.M.val F.warrant M.δ)
      warrant = sym (Old.compare S₀.permit-typed) ∙ M.warrant

    module Home = Clock (E.D.subEnv σ Base.δ) Base.installed (λ _ → refl) Base.automatic

    next-fit = S.liftSub {T = T} {U = U} {θ = σ} {A = G.reply S₀.key} fit
    module Arrival (t : Chart.Receipt (Chart.M.val-key F.key M.δ)) where
      private module Old = Install S₀.receiving S₁.receiving (L.liftS σ) next-fit (G.snocV V (G.replyF S₁.key-typed)) (M.restore t)
      open Old public using (installed; automatic)
      result = Old.Paid.original S₀.callback-typed

      callback : result ≡ M.returned (M.δ , t)
      callback = sym (Old.Paid.compare S₀.callback-typed) ∙ M.callback t
