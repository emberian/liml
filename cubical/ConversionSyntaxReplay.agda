{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplay where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import ConversionSyntaxReplayPrefix
import FirstUnmatchedReply
import ReflectedParametricGrowth
import RelationalReachability
import ReceiptQuantifiers

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Src = C.Source Atom Edge
  module O = Src.O
  module Extension = ReflectedParametricGrowth.Install Atom Edge

  module Growth {m} (Old : O.Ground m) (Fresh : O.Ground.World Old → Type m) where
    module Base = Extension.Growth Old Fresh
    module Left = Src.Run Old
    module Right = Src.Run Base.R
    module Rel = ConversionSyntaxRelation.Over.For Atom Edge Old Base.R Base.rel
    module Core = Rel.K

    -- A query carries a dependent ticket path including its selected
    -- address comparison. Travel carries a square comparing the two routes
    -- in Rel.Related; its execution has one acknowledgment on each side.
    forward : ∀ {x y s o q} (h : Rel.Related {x} {y} s o q) (v : Left.Response x o) →
      isContr (Σ[ u ∈ Right.Response y q ] Rel.replyR h v u)
    forward (Rel.at-port tag h) v = Base.unique-ticket (h .fst) v
    forward (Rel.at-path _ _) _ = (tt* , tt*) , λ _ → refl

    module Runs {Γ x a} (c : Src.Code Γ x a) {γ δ} (e : Core.envR Γ γ δ) where
      module T = Rel.T a {γ} {δ} e
      private
        A : Base.G.World → Type m
        A = λ w → Left.M.El a (γ , w)
        B : Base.G.World → Type m
        B = λ w → Right.M.El a (δ , w)
        values : ∀ {u v} → u ≡ v → A u → B v → Type m
        values = Rel.Old.resultR a {γ} {δ} e
      module Coverage = FirstUnmatchedReply.Analysis Left.signature Right.signature Rel.bridge
        {A = A} {D = B} values
      module Reach = RelationalReachability.Analysis Left.signature Right.signature Rel.bridge
        {A = A} {D = B} values

      old = Left.run c γ
      grown = Right.run c δ
      comparison = Rel.fundamental c {γ} {δ} e

      replay : (ρ : Left.L.P.Play old) → isContr (T.RightLifts comparison ρ)
      replay = T.unique-right forward comparison

      rerun : Left.L.P.Play old → Right.L.P.Play grown
      rerun ρ = replay ρ .fst .fst

      source : Coverage.DecideSources
      source (Rel.at-path _ _) u = inl ((tt* , tt*) , λ _ → refl)
      source (Rel.at-port tag h) (inl u) = inl (Base.unique-old-source (h .fst) u)
      source (Rel.at-port tag h) (inr u) =
        inr (λ { (v , path) → Base.fresh-has-no-predecessor (h .fst) v u path })

      classify : (τ : Right.L.P.Play grown) →
        isContr (Coverage.LeftLifts comparison τ) ⊎ Coverage.FirstUnmatched comparison τ
      classify = Coverage.classify source comparison

      module Image = Reach.Image source comparison replay
      module Quantifiers = ReceiptQuantifiers.Between.Along Left.signature Right.signature Rel.bridge
        {A = A} {D = B} values comparison replay

      -- This property is allowed to inspect the individual receipt, its full
      -- clock route, and the actual result at its reached world.
      box : ∀ {u} (Q : Right.L.P.Play grown → Type u) →
        Right.L.P.Box grown Q ≃ (Left.L.P.Box old (λ ρ → Q (rerun ρ)) ×
          ((τ : Right.L.P.Play grown) → Coverage.FirstUnmatched comparison τ → Q τ))
      box Q = Coverage.Obligations.old-and-new source comparison Q replay

      diamond : ∀ {u} (Q : Right.L.P.Play grown → Type u) →
        Right.L.P.Diamond grown Q ≃ (Left.L.P.Diamond old (λ ρ → Q (rerun ρ)) ⊎
          (Σ[ τ ∈ Right.L.P.Play grown ] (Coverage.FirstUnmatched comparison τ × Q τ)))
      diamond Q = Reach.old-or-new source comparison Q replay

      module Cuts = ConversionSyntaxReplayPrefix.Between Left.signature Right.signature
      module Prefix = Cuts.Lifted Rel.bridge {A = A} {D = B} values

      replay-prefix : (n : ℕ) (α : Cuts.LC.Trace n old) → isContr (Prefix.PrefixLifts n comparison α)
      replay-prefix = λ n → Prefix.unique-prefix forward n comparison

      -- Roll the logical relation forward to the *particular* archived
      -- world witnesses. This includes prefixes whose original continuations
      -- have never returned, and any external evidence for that pair of cuts.
      module Resume (n : ℕ) (α : Cuts.LC.Trace n old) (β : Cuts.RC.Trace n grown)
                    (h : Prefix.PrefixR n comparison α β) where
        old-rest = Cuts.LC.after n old α .snd
        new-rest = Cuts.RC.after n grown β .snd
        cut = Prefix.cutR n comparison α β h
        rest = Prefix.residualR n comparison α β h

        suffix-replay : (past : Left.L.P.Play old-rest) → isContr (T.RightLifts rest past)
        suffix-replay = T.unique-right forward rest

        -- A guard over the continuation can be reused on precisely its
        -- replays. New obligations start at the first unmatched reply
        -- after these archived cuts.
        suffix-box : ∀ {u} (Q : Right.L.P.Play new-rest → Type u) →
          Right.L.P.Box new-rest Q ≃
          (Left.L.P.Box old-rest (λ ρ → Q (suffix-replay ρ .fst .fst)) ×
           ((τ : Right.L.P.Play new-rest) → Coverage.FirstUnmatched rest τ → Q τ))
        suffix-box Q = Coverage.Obligations.old-and-new source rest Q suffix-replay

        suffix-diamond : ∀ {u} (Q : Right.L.P.Play new-rest → Type u) →
          Right.L.P.Diamond new-rest Q ≃
          (Left.L.P.Diamond old-rest (λ ρ → Q (suffix-replay ρ .fst .fst)) ⊎
           (Σ[ τ ∈ Right.L.P.Play new-rest ] (Coverage.FirstUnmatched rest τ × Q τ)))
        suffix-diamond Q = Reach.old-or-new source rest Q suffix-replay
