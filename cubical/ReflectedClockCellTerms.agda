{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedClockCellTerms where

open import Cubical.Foundations.Prelude
import ReflectedCalculus as Core
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedTermIdentity
import ReflectedGlobularTerms

module Signature {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Higher = ReflectedGlobularTerms.For Atom Edge
  module I = ReflectedTermIdentity.Identity Atom Edge using (internal)
  module L = Core.Syntax Atom Edge using (Tm; Key; name; key; atom; idT; equate; Con; empty)

  module At (Γ : L.Con) (a b : Atom) where
    Name = L.name Γ
    s : L.Tm Γ Name
    s = L.key (L.atom a)
    t : L.Tm Γ Name
    t = L.key (L.atom b)
    RouteType = L.idT Name s t
    border : Edge a b → s ≡ t
    border = λ e i → L.key {Γ} (L.equate {Γ} a b e i)
    route : Edge a b → L.Tm Γ RouteType
    route e = I.internal {Γ = Γ} {a = Name} {s = s} {t = t} (border e)

    module HigherRoute = Higher.Present (Edge a b) Γ RouteType route
      using (form; write; archive; open-at)

    module Cell (e f : Edge a b) where
      SheetType = HigherRoute.form 1 (tt* , e , f)
      emit : e ≡ f → L.Tm Γ SheetType
      emit = HigherRoute.write 1 (tt* , e , f)

  module Interpretation {m} (K : Type m) (F : K → Type m) (gate : K → K → K)
    (atom : Atom → K) (edge : ∀ a b → Edge a b → atom a ≡ atom b) where
    module M = Core.Syntax.Model Atom Edge K F gate atom edge using (val; El; Env)
    module Read = ReflectedTermIdentity.Identity.Read Atom Edge K F gate atom edge using (exact)

    module AtCut {Γ} (γ : M.Env Γ) (a b : Atom) where
      open At Γ a b
      abstract
        route-line : (e : Edge a b) → M.val (route e) γ ≡ edge a b e
        route-line e = Read.exact {Γ = Γ} {a = Name} {s = s} {t = t} (border e) γ

        cell-line : ∀ {e f} (h : e ≡ f) →
          M.val (Cell.emit e f h) γ ≡ cong (λ z → M.val (route z) γ) h
        cell-line {e} {f} h = Read.exact {Γ = Γ} {a = RouteType} {s = route e} {t = route f}
          (cong route h) γ

      -- Each clock presentation can itself have paths of any dimension.
      -- This installation assigns their whole globular action, including
      -- the transportation of all intermediate comparison terms.
      module HigherMeaning = Higher.Read.Sector K F gate atom edge
        (Edge a b) Γ RouteType γ route (edge a b) route-line using (meaning; exact)
