{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedRegraft where

open import Cubical.Foundations.Prelude hiding (lower)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeRequestSource as Source
import GenerativeRequestSubstitution as Written
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundMap as Map
import GenerativeReflectedEnvironment as Rep
import GenerativeReflectedMaps as Maps
import GenerativeReflectedRequest as Code
import GenerativeReflectedSelection as Selection

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open Rep.For Atom Edge using (Fields; module R)
  open Maps.For Atom Edge using (regraft)
  open Code.For Atom Edge using (Request; elaborate)
  open Selection.For Atom Edge using (lower; emit; source; commutes)
  private variable
    Γ Δ : L.Ctx
    Ω : R.Con

  -- Source substitution acts on every original raw operand, including
  -- callback redexes under the binder. Interpreting before and after is
  -- a path of full target requests, including the two actual warrants.
  regraft-request : (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ)
    (W : G.Valid T) (V : G.Valid U) (σ : L.Sub Γ Δ) (paid : S.SubFit T U σ) (d : Source.Request T)
    (e : Fields (O.lower-layout h U) Ω) →
    elaborate g W d (regraft g h T U V σ paid e) ≡ elaborate h V (Written.substitute {T = T} {U = U} σ paid d) e
  regraft-request {Γ = Γ} {Δ = Δ} {Ω = Ω} g h T U W V σ paid d e =
    sym left ∙ middle ∙ right
    where
    α = O.lower-layout g T
    β = O.lower-layout h U
    f : Map.Map α β
    f = Map.realize g h T U V σ paid
    moved : Source.Request U
    moved = Written.substitute {T = T} {U = U} σ paid d
    original = lower g {T = T} W d
    new = lower h {T = U} V moved
    loaded : Fields α Ω
    loaded = regraft g h T U V σ paid e
    left : emit α original loaded ≡ elaborate g {T = T} W d loaded
    left = source g {T = T} W d loaded
    right : emit β new e ≡ elaborate h {T = U} V moved e
    right = source h {T = U} V moved e
    middle : emit α original loaded ≡ emit β new e
    middle = commutes {α = α} {β = β} {Ω = Ω} f e original new
      (sym (Map.Paid.selectors g h T U V σ paid d))
