{-# OPTIONS --cubical --safe --guardedness #-}
module EffectHandlerStrategy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
import EffectShape
import EffectTransformersPrograms as E
import ResidentHandler as RH
import ResidentProtocol as RP

-- Private handler state may carry the actual route between the cuts as
-- they are seen by a shared clock. This route controls transport of the
-- returned value at *each* leaf of the transformed effect tree.
module Realize {w c r v d e k h} (S : RP.Signature w c r) (T : RP.Signature v d e)
               (W : Type k) (from : RP.Signature.World S → W) (to : RP.Signature.World T → W)
               (H : RH.Between.Handler S T h)
               (path : ∀ {x y} → RH.Between.Handler.State H x y → from x ≡ to y) where
  module L = EffectShape.For S
  module R = EffectShape.For T
  module I = RH.Between.Using S T H

  finish : ∀ {n} (F : W → Type n) → I.Tail (λ x → F (from x)) (λ y → F (to y))
  finish F x y s a = R.P.ret (subst F (path s) a)

  module At {x y} (s : I.State x y) where
    module Classification = E.Clock S T W from to x y

    run : ∀ {n} (F : W → Type n) → Classification.Input F → Classification.Output F
    run F p = I.runWith p s (finish F)

    module Probe (n : Level) where
      module P = Classification.Probe n

      natural : P.Natural run
      natural F G f p = I.target-bind p s (finish F) (λ y a → R.P.ret (f (to y) a))
        ∙ cong (I.runWith p s) (funExt λ x′ → funExt λ y′ → funExt λ st → funExt λ a →
           cong R.P.ret (across (path st) a))
        ∙ sym (I.source-bind p (λ x′ a → L.P.ret (f (from x′) a)) s (finish G))
        where
        across : ∀ {x y} (p : x ≡ y) (a : F x) →
                 f y (subst F p a) ≡ subst G p (f x a)
        across {x} p a = J (λ y p → f y (subst F p a) ≡ subst G p (f x a))
          (cong (f x) (substRefl {B = F} a) ∙ sym (substRefl {B = G} (f x a))) p

      strategy : Classification.Strategy
      strategy = P.read run

      correct : (F : P.Family) (p : Classification.Input F) →
                Classification.run strategy F p ≡ run F p
      correct = P.sound run natural

      unique : (m : Classification.Strategy)
             → ((F : P.Family) (p : Classification.Input F) → Classification.run m F p ≡ run F p)
             → m ≡ strategy
      unique m agrees = sym (P.recover m) ∙ P.detect (Classification.run m) run agrees

-- Run two vats serially, then recover a single strategy. The comparison
-- retains both the selected source receipt and its composite clock path.
module Fusion {w c r v d e w′ c′ r′ k h h′}
              (S : RP.Signature w c r) (T : RP.Signature v d e) (U : RP.Signature w′ c′ r′)
              (W : Type k) (a : RP.Signature.World S → W)
              (b : RP.Signature.World T → W) (c₀ : RP.Signature.World U → W)
              (H : RH.Between.Handler S T h) (K : RH.Between.Handler T U h′)
              (p : ∀ {x y} → RH.Between.Handler.State H x y → a x ≡ b y)
              (q : ∀ {y z} → RH.Between.Handler.State K y z → b y ≡ c₀ z) where
  module O = RH.Compose S T U H K
  module F = Realize S T W a b H p
  module G = Realize T U W b c₀ K q
  module FG = Realize S U W a c₀ O.composed (λ { (y , s , t) → p s ∙ q t })
  private module Target = RP.Protocol U

  module At {x y z} (s : F.I.State x y) (t : G.I.State y z) where
    module A = E.Across S T U W a b c₀ x y z
    module First = F.At s
    module Next = G.At t
    module All = FG.At (y , s , t)

    action : ∀ {n} (V : W → Type n) (source : A.Both.Input V)
            → All.run V source ≡ Next.run V (First.run V source)
    action V source = cong (FG.I.runWith source (y , s , t))
      (funExt λ x′ → funExt λ z′ → funExt λ { (y′ , s′ , t′) → funExt λ u →
        cong Target.ret (substComposite V (p s′) (q t′) u) })
      ∙ O.fusion source s t (F.finish V) (G.finish V)

    module Compare (n : Level) where
      budget = ℓ-max n (ℓ-max r e)
      module P = First.Probe budget
      module Q = Next.Probe budget
      module PQ = All.Probe budget

      extract-composite : A.chain P.strategy Q.strategy ≡ PQ.strategy
      extract-composite = PQ.unique (A.chain P.strategy Q.strategy) λ V source →
        A.executes-chain P.strategy Q.strategy V source
        ∙ cong (A.Then.run Q.strategy V) (P.correct V source)
        ∙ Q.correct V (First.run V source)
        ∙ sym (action V source)
