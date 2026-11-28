{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireShipment where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as P
import GenerativeAnnotatedMap as M
import GenerativeWire as W
import GenerativeWireScope as F
import GenerativeShipmentQuotation as Q

record Payload : Type where
  constructor payload
  field
    origin destination : List W.RawForm
    program : W.RawTerm
    operands : List W.RawTerm

record Message : Type where
  constructor message
  field
    from to : L.Ctx
    arity : L.Ty
    trees : Payload

record Code (Γ Δ : L.Ctx) (a : L.Ty) : Type where
  constructor code
  field
    origin : P.ScopeCode Γ
    destination : P.ScopeCode Δ
    program : N.ExprCode Γ a
    operands : M.Args Δ Γ

emit : ∀ {Γ Δ a} → Code Γ Δ a → Payload
emit (code s u e m) = payload (F.emitScope s) (F.emitScope u) (W.emitE e) (F.emitArgs m)

decode : (Γ Δ : L.Ctx) (a : L.Ty) (w : Payload) →
  Dec (Σ[ c ∈ Code Γ Δ a ] emit c ≡ w)
decode Γ Δ a (payload s t e m) with F.decodeScope Γ s | F.decodeScope Δ t
                                    | W.decodeE Γ a e | F.decodeArgs Γ Δ m
... | no bad | _ | _ | _ =
  no (λ { (c , p) → bad (Code.origin c , cong Payload.origin p) })
... | yes _ | no bad | _ | _ =
  no (λ { (c , p) → bad (Code.destination c , cong Payload.destination p) })
... | yes _ | yes _ | no bad | _ =
  no (λ { (c , p) → bad (Code.program c , cong Payload.program p) })
... | yes _ | yes _ | yes _ | no bad =
  no (λ { (c , p) → bad (Code.operands c , cong Payload.operands p) })
... | yes (s′ , p) | yes (t′ , q) | yes (e′ , r) | yes (m′ , k) =
  yes (code s′ t′ e′ m′ , (λ i → payload (p i) (q i) (r i) (k i)))

unique : ∀ {Γ Δ a} (c d : Code Γ Δ a) → emit c ≡ emit d → c ≡ d
unique (code s u e m) (code t v f n) p i = code
  (F.uniqueScope s t (cong Payload.origin p) i)
  (F.uniqueScope u v (cong Payload.destination p) i)
  (W.uniqueE {x = e} {y = f} (cong Payload.program p) i)
  (F.uniqueArgs m n (cong Payload.operands p) i)

shipment : ∀ {Γ Δ a} → Code Γ Δ a → M.Shipment
shipment {Γ} {Δ} {a} (code s t e m) = M.ship (P.program Γ a s e) Δ t m

layout : (s : M.Shipment) →
  Code (P.spine (M.source s)) (M.target-spine s) (P.arity (M.source s))
layout (M.ship (P.program _ _ s e) _ u m) = code s u e m

encode : M.Shipment → Message
encode s = message (P.spine (M.source s)) (M.target-spine s) (P.arity (M.source s))
  (emit (layout s))

Receipt : Message → Type
Receipt (message Γ Δ a w) = Σ[ c ∈ Code Γ Δ a ] (emit c ≡ w) × M.Accepted (shipment c)

receive : (w : Message) → Dec (Receipt w)
receive (message Γ Δ a w) = F.checkUnique w (decode Γ Δ a w) unique
  (λ c → M.Accepted (shipment c)) (λ c → M.receive (shipment c))

-- For independent raw input a receipt identifies both reconstructed
-- telescopes and the exact reindexed result of installing the body.
module At (w : Message) (r : Receipt w) where
  packet = shipment (fst r)
  local = M.source packet

  installed : G.Has (P.scope (M.target packet))
    (G.subTy (M.terms (M.arguments packet)) (P.result local))
    (L.substT (M.terms (M.arguments packet)) (N.term (P.body local)))
  installed = M.install packet (snd (snd r))

-- Parsing and type checking an emitted message produces fresh local
-- receipts. The parser's uniqueness identifies the received code with
-- the original without identifying arbitrary typing or cut witnesses.
recheck : (s : M.Shipment) → M.Accepted s → M.Accepted s
recheck (M.ship (P.program Γ a s e) Δ u m) h with
  receive (message Γ Δ a (emit (code s u e m)))
... | no bad = Empty.rec (bad (code s u e m , refl , h))
... | yes (c , p , w) = subst (λ k → M.Accepted (shipment k))
  (unique c (code s u e m) p) w

module Send {Γ Δ a} {T : G.Tel Γ} {U : G.Tel Δ} {A : G.Ty Γ a}
            {t : L.Term Γ a} (v : G.Valid T) (w : G.Valid U) (d : G.Has T A t)
            (σ : L.Sub Γ Δ) (fit : S.SubFit T U σ) where
  module Written = Q.Send v w d σ fit

  wire : Message
  wire = encode Written.shipment

  receipt : Receipt wire
  receipt = layout Written.shipment , refl , Written.accepted

  -- The generated message goes through the unindexed, fallible input
  -- path and still yields the claimed dependent result under this map.
  installed : G.Has U (G.subTy σ A) (L.substT σ t)
  installed = transport
    (λ i → G.Has (P.ScopeImage.ancestry (P.quoteScope w) i) (Written.result i) (Written.written i))
    (M.install Written.shipment (recheck Written.shipment Written.accepted))
