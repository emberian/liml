{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePairPacking where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaStructure as LS
import GenerativeTelescope as G
import GenerativeTelescopeActions as E
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotationTraversal as Tr
import GenerativeAnnotationMovement as M
import GenerativeAnnotatedMap as Map
import GenerativeMonicRegraft as Mono
import GenerativePairChart as Pair
import GenerativeSplitRegraft as Split

module Over {Γ : L.Ctx} {a b : L.Ty} (T : G.Tel Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b)
  (V : G.Valid T) (F : G.Form T A) (H : G.Form (G.snoc T A) B) where
  open Pair.Chart {Γ} {a} {b} using (Old; New; forward; decode; beta)
  open Pair.Chart.Over T A B using (source; target)
  open Pair.Chart.Over.At T A B V F H using (before; after)

  private
    down : L.Ren Γ Old
    down v = L.vs (L.vs v)

    context : S.RenFit T source down
    context v = E.ren-comp L.wk L.wk (G.lookup T v)

    prefix : ∀ {c} (X : G.Ty Γ c) → G.subTy decode (G.wkTy X) ≡ G.renTy down X
    prefix X = E.sub-ren L.wk decode X ∙ Tr.as-renaming down X

    at-first : G.atTy (G.renTy (L.liftR down) B) (L.var (L.vs L.vz)) ≡ G.wkTy B
    at-first = E.sub-ren (L.liftR down) (L.single (L.var (L.vs L.vz))) B ∙
      E.sub-ext {θ = λ v → L.single (L.var (L.vs L.vz)) (L.liftR down v)}
        {τ = Tr.asSub L.wk} (λ { L.vz → refl ; (L.vs v) → refl }) B ∙ Tr.as-renaming L.wk B

  typed : S.SubFit target source decode
  typed L.vz = S.retag (sym (prefix (G.sigma A B))) (G.pair
    (S.renameForm (S.liftRen {T = T} {U = source} {r = down} {A = A} context) H)
    (S.retag (E.ren-comp L.wk L.wk A) (G.var (L.vs L.vz)))
    (S.retag (sym at-first) (G.var L.vz)))
  typed (L.vs v) = S.retag (context v ∙ sym (prefix (G.lookup T v))) (G.var (down v))

  -- Quote the reverse program and all its declarations using the same
  -- finite map representation a receiver checks when opening a shipment.
  module Reverse = Map.MapImage (Map.quoteMap target {source} decode typed)
  backward : Tr.Sub New Old
  backward = M.slots Reverse.code

  paid : M.Substitution.Fit backward target source
  paid = M.paid-fit target source Reverse.code Reverse.paid

  erases : LS.SubEq (Tr.erase backward) decode
  erases v = M.slots-erase Reverse.code v ∙ (λ i → Reverse.erases i v)

  round-trip : Split.Returns forward (Tr.erase backward)
  round-trip v = L.eq-trans (LS.eq-path (LS.subst-cong erases (Tr.erase forward v))) (beta v)

  private
    pair-eta : ∀ {c} (v : L.Var New c) → L.substT (Tr.erase forward) (decode v) L.≈ L.var v
    pair-eta L.vz = L.eq-sym (L.eq-eta-pair (L.var L.vz))
    pair-eta (L.vs v) = L.eq-refl

  other-round-trip : Split.Returns backward (Tr.erase forward)
  other-round-trip v = L.eq-trans (LS.eq-path (cong (L.substT (Tr.erase forward)) (erases v))) (pair-eta v)

  monic : Mono.Sub.Monic backward
  monic = Split.monic backward (Tr.erase forward) other-round-trip

  module Packet = Mono.Relocate.Frame backward monic target source after before paid
