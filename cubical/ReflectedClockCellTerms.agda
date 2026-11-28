{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedClockCellTerms where

open import Cubical.Foundations.Prelude
import ReflectedCalculus as Core
import ReflectedTermIdentity

module Signature {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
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

    module Cell (e f : Edge a b) where
      SheetType = L.idT RouteType (route e) (route f)
      emit : e ≡ f → L.Tm Γ SheetType
      emit h = I.internal {Γ = Γ} {a = RouteType} {s = route e} {t = route f} (cong route h)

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
