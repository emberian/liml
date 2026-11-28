{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireRelay where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeContext as X
import GenerativeTelescopeReadback as T
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotatedScope as P
import GenerativeAnnotatedMap as M
import GenerativeWireShipment as Wire

-- The two messages carry independent bodies, declaration lists, and
-- argument lists. A matching erased middle spine lets us compare their
-- full dependent declarations. Families in corresponding slots may
-- present the same key by distinct beta-eta convertible expressions.
module Check {Γ Δ Θ a b} (l r : Wire.Payload) where
  Lhs = Wire.message Γ Δ a l
  Rhs = Wire.message Δ Θ b r
  Middle : Wire.Code Γ Δ a → Wire.Code Δ Θ b → Type
  Middle c d = P.scope (Wire.Code.destination c) X.≋ P.scope (Wire.Code.origin d)

  record Receipt : Type where
    constructor link
    field
      first : Wire.Receipt Lhs
      second : Wire.Receipt Rhs
      middle : Middle (fst first) (fst second)

  receive : Dec Receipt
  receive with Wire.receive Lhs | Wire.receive Rhs
  ... | no bad | _ = no (λ x → bad (Receipt.first x))
  ... | yes _ | no bad = no (λ x → bad (Receipt.second x))
  ... | yes x | yes y with T.conversion (P.scope (Wire.Code.destination (fst x))) (P.scope (Wire.Code.origin (fst y)))
  ...   | yes p = yes (link x y p)
  ...   | no bad = no reject
    where
    reject : Receipt → _
    reject (link x′ y′ p) = bad (transport (λ i → Middle
      (Wire.unique (fst x′) (fst x) (fst (snd x′) ∙ sym (fst (snd x))) i)
      (Wire.unique (fst y′) (fst y) (fst (snd y′) ∙ sym (fst (snd y))) i)) p)

  module Compile (accepted : Receipt) where
    module R = Receipt accepted
    module First = Wire.Code (fst R.first)
    module Second = Wire.Code (fst R.second)
    left = snd (snd R.first)
    right = snd (snd R.second)
    origin = P.scope First.origin
    before = P.scope First.destination
    after = P.scope Second.origin
    target = P.scope Second.destination
    σ : L.Sub Γ Δ
    σ = M.terms First.operands
    τ : L.Sub Δ Θ
    τ = M.terms Second.operands

    first : S.SubFit origin before σ
    first = M.formMap First.operands (P.valid First.origin (fst (fst left)))
      (P.valid First.destination (fst (snd left))) (snd (snd left))

    seam : S.SubFit before after L.idS
    seam = X.redeclare (P.valid First.destination (fst (snd left))) R.middle

    second : S.SubFit after target τ
    second = M.formMap Second.operands (P.valid Second.origin (fst (fst right)))
      (P.valid Second.destination (fst (snd right))) (snd (snd right))

    leg : L.Sub Γ Δ
    leg v = L.substT L.idS (σ v)

    rebound : S.SubFit origin after leg
    rebound = S.compose {T = origin} {before} {after} first seam

    composite : L.Sub Γ Θ
    composite v = L.substT τ (leg v)

    fused : S.SubFit origin target composite
    fused = S.compose {T = origin} {after} {target} rebound second

    private module Encoded = M.MapImage (M.quoteMap origin composite fused)

    code : Wire.Code Γ Θ a
    code = Wire.code First.origin Second.destination First.program Encoded.code

    -- Re-export the inlined substitution in a single raw message as
    -- well. Its original body remains parked. Each target operand checks
    -- at the complete new prefix, including functions and higher pairs.
    wire : Wire.Message
    wire = Wire.encode (Wire.shipment code)

    wrote : Path (L.Sub Γ Θ) (M.terms (Wire.Code.operands code)) composite
    wrote = Encoded.erases

    reopens : Wire.Receipt wire
    reopens = code , refl , fst left , fst (snd right) , Encoded.paid
