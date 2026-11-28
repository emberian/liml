{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchSource where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeBranchSyntax as Grammar

reply-scope : ∀ {Γ} (s : G.Tel Γ) → O.Operand s → G.Tel (Γ L.▻ L.ticket)
reply-scope s h = G.snoc s (G.reply (O.Operand.key h))

private
  module B (Addr : Type) = Grammar.Syntax Q.Scope (λ w → O.Operand (snd w))
    (λ w h → O.Operand (reply-scope (snd w) h)) Q.next Addr

open B public using (demand; finish; follow; inspect)
Block : Type → ∀ {Γ} → G.Tel Γ → Type
Block Addr {Γ} s = B.Block Addr (Γ , s)
Ways : Type → ∀ {Γ} (s : G.Tel Γ) → O.Operand s → Type
Ways Addr {Γ} s h = B.Ways Addr (Γ , s) h

-- Embed every existing observation frame. A branch return selects one
-- paid result; a shared suffix can use the selected result at its own type.
graft : ∀ {Addr Γ} {s : G.Tel Γ} {h : O.Operand s} →
  (O.Operand (reply-scope s h) → Ways Addr s h) → O.Route Addr (reply-scope s h) → Ways Addr s h
graft last (O.send p) = last p
graft last (O.inspect a p y n) = inspect a p (graft last y) (graft last n)

embed : ∀ {Addr Γ} {s : G.Tel Γ} → Q.Source Addr s → Block Addr s
embed (Q.finish (O.ask h t)) = demand h (graft finish t)
embed (Q.followed (O.ask h t) rest) = demand h (graft (λ p → follow p (embed rest)) t)

mutual
  reindex : ∀ {Addr Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) →
    Z.SubFit s t σ → Block Addr s → Block Addr t
  reindex {s = s} {t} σ fit (demand h r) = demand (O.Substitution.operand σ fit h) (reindexWays {s = s} {t} σ fit h r)

  reindexWays : ∀ {Addr Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ)
    (fit : Z.SubFit s t σ) (h : O.Operand s) → Ways Addr s h → Ways Addr t (O.Substitution.operand σ fit h)
  reindexWays {s = s} {t} σ fit h r = go r
    where
    lifted-fit = Z.liftSub {T = s} {U = t} {θ = σ} {A = G.reply (O.Operand.key h)} fit
    move = O.Substitution.operand (L.liftS σ) lifted-fit
    go : ∀ {Addr} → Ways Addr s h → Ways Addr t (O.Substitution.operand σ fit h)
    go (finish p) = finish (move p)
    go (follow p next) = follow (move p)
      (reindex (L.liftS (L.liftS σ)) (Q.output-fit {s = s} {t = t} {σ = σ} fit) next)
    go (inspect a p l r) = inspect a (move p) (go l) (go r)
