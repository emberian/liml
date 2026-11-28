{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAscriptionProbe where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Relation.Nullary using (no; yes)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
open import GenerativeAnnotation
import GenerativeAnnotationCheck as Check
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestGate as Gate

-- A lambda binds a hypothetical input, so constructing the distinction
-- needs no inhabitant of its domain. The request keeps the ascription in
-- an unused function argument; beta readback necessarily discards it.
module Source {Γ a} (domain : FormCode Γ a) (claim : FormCode (Γ L.▻ a) a)
  (k : L.Var Γ L.key) (w : L.Var Γ L.ticket) where
  assertion = asC (varC L.vz) claim
  witness = lamC domain assertion
  key = appC (lamC (piC domain claim) (varC (L.vs k))) witness

  frame : Raw.Operands Γ
  frame = Raw.frame key (varC w) (varC (L.vs k)) (varC L.vz)

  reduces : term key L.≈ L.var k
  reduces = L.eq-beta (L.var (L.vs k)) (term witness)

  module At (T : G.Tel Γ) (V : G.Valid T) where
    module R = Raw.At T V frame

    -- Even an unused function argument has to check at its written cut.
    condition = G.wkTy (family domain) G.≅ family claim

    extract : R.KeyOK → condition
    extract p = snd (snd (snd (fst (snd (fst p)))))

    refuse : (condition → ⊥) → R.grade R.receive ≡ Gate.key-error
    refuse wrong with Check.expect V G.nameF key
    ... | no _ = refl
    ... | yes p = rec (wrong (extract p))

    module Authorized (df : OkayF T domain) (cf : OkayF (G.snoc T (family domain)) claim)
      (licensed-key : G.lookup T k ≡ G.name)
      (licensed-warrant : G.lookup T w G.≅ G.reply (L.var k)) where

      ascription : condition → Okay (G.snoc T (family domain)) assertion
      ascription e = tt , cf , e

      key-ok : condition → R.KeyOK
      key-ok e = (((df , cf) , tt) , ((df , ascription e) , Eq.eq-refl (family (piC domain claim)))) ,
        Eq.eq-path (cong (λ A → G.atTy (G.wkTy A) (term witness)) licensed-key)

      receipt : condition → R.Receipt
      receipt e = R.checked (key-ok e)
        (tt , Eq.eq-trans licensed-warrant (G.eq-reply (L.eq-sym reduces)))
        (tt , Eq.eq-path (cong G.wkTy licensed-key))
        (tt , G.eq-reply (S.rename-eq L.wk reduces))

      admit : condition → R.grade R.receive ≡ Gate.ready
      admit e = R.complete R.receive (receipt e)
