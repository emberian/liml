{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeShipmentQuotation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as P
import GenerativeAnnotatedMap as M

-- Run the producer at arbitrary source and destination telescopes. The
-- constructed packet contains only the two scope codes, the annotated
-- program and a finite spine of annotated arguments. Neither endpoint
-- contributes a proof object to the archived packet.
module Send {Γ Δ a} {T : G.Tel Γ} {U : G.Tel Δ} {A : G.Ty Γ a}
            {t : L.Term Γ a} (v : G.Valid T) (w : G.Valid U) (d : G.Has T A t)
            (σ : L.Sub Γ Δ) (fit : S.SubFit T U σ) where

  private
    module Src = P.ProgramImage (P.pack v d)
    module Dst = P.ScopeImage (P.quoteScope w)
    module Map = M.MapImage (M.quoteMap T σ fit)

  shipment : M.Shipment
  shipment = M.ship (P.program Γ a Src.declarationsC Src.bodyC) Δ Dst.code Map.code

  accepted : M.Accepted shipment
  accepted = Src.checked , Dst.checked ,
    subst (λ X → M.Paid (P.scope Src.declarationsC) X Map.code) (sym Dst.ancestry)
      (subst (λ X → M.Paid X U Map.code) (sym Src.ancestry) Map.paid)

  written : L.substT (M.terms Map.code) (N.term Src.bodyC) ≡ L.substT σ t
  written i = L.substT (Map.erases i) (Src.erases i)

  result : G.subTy (M.terms Map.code) (P.result (M.source shipment)) ≡ G.subTy σ A
  result i = G.subTy (Map.erases i) (Src.principal i)

  -- Ask the receiver to recheck the message. The sender proves the
  -- negative branch impossible. The positive branch uses the receiver's
  -- own receipts to install the program, then identifies precisely its
  -- destination telescope, result family and executed source syntax.
  recovered : G.Has U (G.subTy σ A) (L.substT σ t)
  recovered with M.receive shipment
  ... | yes local = transport
    (λ i → G.Has (Dst.ancestry i) (result i) (written i))
    (M.install shipment local)
  ... | no refuted = Cubical.Data.Empty.rec (refuted accepted)
