{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairChart where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as E
import GenerativeAnnotation as N
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as M
import GenerativeMonicRegraft as Mono
import GenerativeSplitRegraft as Split

private variable
  Γ : L.Ctx
  a b : L.Ty

-- The old b-slot may depend on the preceding a-slot. One new declaration
-- now carries both values. Written references become actual projections.
module Chart {Γ : L.Ctx} {a b : L.Ty} where
  Old = Γ L.▻ a L.▻ b
  New = Γ L.▻ (a L.⊗ b)

  forward : Tr.Sub Old New
  forward L.vz = N.secondC (N.varC L.vz)
  forward (L.vs L.vz) = N.firstC (N.varC L.vz)
  forward (L.vs (L.vs v)) = N.varC (L.vs v)

  decode : L.Sub New Old
  decode L.vz = L.pairT (L.var (L.vs L.vz)) (L.var L.vz)
  decode (L.vs v) = L.var (L.vs (L.vs v))

  beta : Split.Returns forward decode
  beta L.vz = L.eq-beta-second _ _
  beta (L.vs L.vz) = L.eq-beta-first _ _
  beta (L.vs (L.vs v)) = L.eq-refl

  monic : Mono.Sub.Monic forward
  monic = Split.monic forward decode beta

  module Over (T : G.Tel Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b) where
    source = G.snoc (G.snoc T A) B
    target = G.snoc T (G.sigma A B)

    private
      θ : L.Sub Old New
      θ = Tr.erase forward

      prefix : ∀ {c} (F : G.Ty Γ c) → G.subTy θ (G.wkTy (G.wkTy F)) ≡ G.wkTy F
      prefix F = E.sub-ren L.wk θ (G.wkTy F) ∙ E.sub-ren L.wk (λ v → θ (L.vs v)) F ∙ Tr.as-renaming L.wk F

      -- The second projection reads B at its actual first projection.
      second : G.atTy (G.renTy (L.liftR L.wk) B) (L.firstT (L.var L.vz)) ≡ G.subTy θ (G.wkTy B)
      second = E.sub-ren (L.liftR L.wk) (L.single (L.firstT (L.var L.vz))) B ∙
        E.sub-ext {θ = λ v → L.single (L.firstT (L.var L.vz)) (L.liftR L.wk v)}
          {τ = λ v → θ (L.vs v)} (λ { L.vz → refl ; (L.vs v) → refl }) B ∙ sym (E.sub-ren L.wk θ B)

    paid : M.Substitution.Fit forward source target
    paid L.vz = tt , E.eq-path second
    paid (L.vs L.vz) = tt , E.eq-path (sym (prefix A))
    paid (L.vs (L.vs v)) = tt , E.eq-path (sym (prefix (G.lookup T v)))

    module At (V : G.Valid T) (F : G.Form T A) (H : G.Form (G.snoc T A) B) where
      before = G.snocV (G.snocV V F) H
      after = G.snocV V (G.sigmaF F H)

      -- All four gates survive this change of presentation, including
      -- the dependent comparisons under the continuation's incoming reply.
      module Packet = Mono.Relocate.Frame forward monic source target before after paid
