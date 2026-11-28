{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundMap as Map
import GenerativeReflectedEnvironment as Rep

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open Rep.For Atom Edge using (Fields; declare-grant; pull; module N; module R)
  open Fields

  private variable
    Γ Δ Θ : L.Ctx
    α β χ : O.Layout Γ
    Ω Ψ : R.Con

  Ticket : Fields α Ω → L.Var _ L.key → Type ℓ
  Ticket e v = R.Tm _ (R.reply (address e v))

  relabel : (f : Map.Map α β) → Fields β Ω → Fields α Ω
  relabel f e .address v = address e (Map.keys f v)
  relabel f e .grant v = subst (Ticket e) (Map.owns f v) (grant e (Map.tickets f v))

  identity : (e : Fields α Ω) → relabel (Map.identity α) e ≡ e
  identity e i .address = address e
  identity e i .grant v = substRefl {B = Ticket e} (grant e v) i

  composite : (f : Map.Map α β) (g : Map.Map β χ) (e : Fields χ Ω) →
    relabel (Map.then f g) e ≡ relabel f (relabel g e)
  composite f g e i .address v = address e (Map.keys g (Map.keys f v))
  composite f g e i .grant v = substComposite (Ticket e) (Map.owns g (Map.tickets f v))
    (cong (Map.keys g) (Map.owns f v)) (grant e (Map.tickets g (Map.tickets f v))) i

  -- Reflected context changes act on the code in each field. These
  -- commute with a source owner-preserving change even at the warrant.
  interchange : (f : Map.Map α β) (e : Fields β Ω) (σ : R.Sub Ψ Ω) →
    relabel f (pull e σ) ≡ pull (relabel f e) σ
  interchange f e σ i .address v = R.at (address e (Map.keys f v)) σ
  interchange f e σ i .grant v = substCommSlice (Ticket e) (Ticket (pull e σ))
    (λ k t → N.ticket (address e k) σ t) (Map.owns f v) (grant e (Map.tickets f v)) i

  -- Descending into the arriving reply preserves its actual term while
  -- every older lexical warrant traverses the same drop substitution.
  under-reply : (f : Map.Map α β) (k : L.Var _ L.key) (e : Fields β Ω) →
    relabel (Map.lift-reply f k) (declare-grant e (Map.keys f k)) ≡ declare-grant (relabel f e) k
  under-reply f k e i .address (L.vs v) = R.at (address e (Map.keys f v)) R.drop
  under-reply f k e i .grant L.vz =
    substRefl {B = Ticket (declare-grant e (Map.keys f k))} {x = L.vs (Map.keys f k)} (grant (declare-grant e (Map.keys f k)) L.vz) i
  under-reply f k e i .grant (L.vs v) = substCommSlice (Ticket e)
    (λ z → R.Tm _ (R.reply (R.at (address e z) (R.drop {a = R.reply (address e (Map.keys f k))}))))
    (λ z t → N.ticket (address e z) R.drop t) (Map.owns f v) (grant e (Map.tickets f v)) i

  regraft : (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ) (V : G.Valid U)
    (σ : L.Sub Γ Δ) → S.SubFit T U σ → Fields (O.lower-layout h U) Ω → Fields (O.lower-layout g T) Ω
  regraft g h T U V σ paid = relabel (Map.realize g h T U V σ paid)

  same-input : (g : Q.Ground Γ) (T : G.Tel Γ) (V : G.Valid T) (e : Fields (O.lower-layout g T) Ω) →
    regraft g g T T V L.idS (S.identity {T = T}) e ≡ e
  same-input g T V e = cong (λ m → relabel m e) (Map.realize-id g T V) ∙ identity e
