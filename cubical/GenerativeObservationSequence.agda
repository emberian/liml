{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationSequence where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as O

-- Each turn's selected return binds its own name and a ticket at that name.
-- The address of the request that ran need not be the returned name.
result-arity : L.Ctx → L.Ctx
result-arity Γ = Γ L.▻ L.key L.▻ L.ticket

output : ∀ {Γ} → G.Tel Γ → G.Tel (result-arity Γ)
output s = G.snoc (G.snoc s G.name) (G.reply (L.var L.vz))

output-valid : ∀ {Γ} {s : G.Tel Γ} → G.Valid s → G.Valid (output s)
output-valid v = G.snocV (G.snocV v G.nameF) (G.replyF (G.var L.vz))

-- The same first-order spine serves checked source and erased wire.
-- Ordinary requests and installed reads are the existing observation frame.
data Steps {Index : Type} (advance : Index → Index) (Frame : Index → Type)
           (s : Index) : Type where
  finish : Frame s → Steps advance Frame s
  followed : Frame s → Steps advance Frame (advance s) → Steps advance Frame s

Scope = Σ L.Ctx G.Tel

next : Scope → Scope
next (Γ , s) = result-arity Γ , output s

Source : Type → ∀ {Γ} → G.Tel Γ → Type
Source Addr {Γ} s = Steps next (λ w → O.Frame Addr (snd w)) (Γ , s)

output-fit : ∀ {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} {σ : L.Sub Γ Δ} →
  Z.SubFit s t σ → Z.SubFit (output s) (output t) (L.liftS (L.liftS σ))
output-fit {s = s} {t} {σ} fit =
  Z.liftSub {T = G.snoc s G.name} {U = G.snoc t G.name} {θ = L.liftS σ}
    {A = G.reply (L.var L.vz)} (Z.liftSub {T = s} {U = t} {θ = σ} {A = G.name} fit)

reindex : ∀ {Addr Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) →
  Z.SubFit s t σ → Source Addr s → Source Addr t
reindex σ f (finish r) = finish (O.reindex σ f r)
reindex {s = s} {t} σ f (followed r rest) = followed (O.reindex σ f r)
  (reindex (L.liftS (L.liftS σ)) (output-fit {s = s} {t = t} {σ = σ} f) rest)
