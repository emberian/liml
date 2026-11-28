{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteIterationRelation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import EffectFiniteIteration as I
import ReflectedCommandRelations

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (Port : Type ℓ) (name : Port → Atom) where
  module L = I.Source Atom Edge Port name
  module O = L.O
  module S = L.S

  module Across {m} (G H : O.Ground m) (B : O.GroundRel G H m)
      (left : (s : Port) → O.Ground.Ticket G (O.Ground.point G (name s)) → ℕ)
      (right : (s : Port) → O.Ground.Ticket H (O.Ground.point H (name s)) → ℕ)
      (respects : (s : Port) (v : _) (u : _) →
        O.GroundRel.TicketR B (O.GroundRel.pointR B (name s)) v u → left s v ≡ right s u) where
    module D = O.GroundRel B
    module F = L.Interpret G left
    module K = L.Interpret H right
    module J = ReflectedCommandRelations.Interpret.For Atom Edge G H B
    module Core = J.Core

    reading : ∀ {Γ q} (s : Port) (site : L.Site s Γ q) {γ δ} (e : Core.envR Γ γ δ) →
      (v : _) (u : _) → D.TicketR (Core.KeyVal q γ δ e) v u → F.reading s site γ v ≡ K.reading s site δ u
    reading s L.named e = respects s
    reading s (L.reindex site σ) {γ} {δ} e =
      reading s site {F.M.env σ γ} {K.M.env σ δ} (Core.SubVal σ γ δ e)

    data Blocks {x y} (at : D.WorldR x y) : F.C.Activity x → K.C.Activity y → Type m where
      done : Blocks at F.C.done K.C.done
      send : ∀ {q q′ w w′ k k′} (keys : D.WorldR q q′)
        (grant : D.TicketR (D.policyR at keys) w w′) →
        ((v : _) (u : _) → D.TicketR keys v u → Blocks at (k v) (k′ u)) →
        Blocks at (F.C.send q w k) (K.C.send q′ w′ k′)

    seqR : ∀ {x y} {at : D.WorldR x y} {b c d f} → Blocks at b c → Blocks at d f →
           Blocks at (F.C.compose b d) (K.C.compose c f)
    seqR done d = d
    seqR (send q w k) d = send q w (λ v u t → seqR (k v u t) d)

    timesR : ∀ {x y} {at : D.WorldR x y} {b c} (n : ℕ) → Blocks at b c →
             Blocks at (F.C.times n b) (K.C.times n c)
    timesR zero bc = done
    timesR (suc n) bc = seqR bc (timesR n bc)

    blockR : ∀ {Γ x n} (b : L.Block Γ x n) {γ δ} (e : Core.envR Γ γ δ) (ns : I.Counts n) →
             Blocks (Core.KeyVal x γ δ e) (F.block b γ ns) (K.block b δ ns)
    blockR L.skip e ns = done
    blockR (L.emit q w) {γ} {δ} e ns = send (Core.KeyVal q γ δ e) (Core.Val w γ δ e) (λ _ _ _ → done)
    blockR (L.block-seq b c) {γ} {δ} e ns = seqR (blockR b {γ} {δ} e ns) (blockR c {γ} {δ} e ns)
    blockR (L.repeat k b) {γ} {δ} e ns = timesR (I.count k ns) (blockR b {γ} {δ} e ns)
    blockR {x = x} (L.inspect {q = q} s site w b) {γ} {δ} e ns =
      send (Core.KeyVal q γ δ e) (Core.Val w γ δ e) (λ v u d →
        subst (λ z → Blocks (Core.KeyVal x γ δ e)
          (F.block b (γ , v) (ns , F.reading s site γ v))
          (K.block b (δ , u) (ns , z)))
          (reading s site {γ} {δ} e v u d)
          (blockR b {γ , v} {δ , u} (e , d) (ns , F.reading s site γ v)))
    blockR (L.repeat-zero b i) e ns = done
    blockR (L.repeat-suc k b i) {γ} {δ} e ns =
      seqR (blockR b {γ} {δ} e ns) (timesR k (blockR b {γ} {δ} e ns))

    module At {Γ} (a : S.Ty (S.names Γ)) {γ δ} (e : Core.envR Γ γ δ) where
      module T = J.Trace a {γ} {δ} e

      prefix : ∀ {x y} {s : D.WorldR x y} {b c p q} → Blocks s b c → T.ProgramR s p q →
               T.ProgramR s (F.C.lower b p) (K.C.lower c q)
      prefix done tail = tail
      prefix {s = at} (send q w k) tail =
        T.callR (q , w , (λ _ _ _ → at)) (λ v u d → prefix (k v u d) tail)

    -- This relates the full open interaction, including the warrant and
    -- possible successor cuts of every call issued by each iteration.
    executeR : ∀ {Γ x a n} (c : L.Code Γ x a n) {γ δ} (e : Core.envR Γ γ δ) (ns : I.Counts n) →
      J.Trace.ProgramR a {γ} {δ} e (Core.KeyVal x γ δ e) (F.execute c γ ns) (K.execute c δ ns)
    executeR (L.embedded c) {γ} {δ} e ns = J.executeR c {γ} {δ} e
    executeR {a = a} (L.before b k) {γ} {δ} e ns =
      At.prefix a {γ} {δ} e (blockR b {γ} {δ} e ns) (executeR k {γ} {δ} e ns)
    executeR {x = x} {a = a} (L.measure {q = q} s site w route k) {γ} {δ} e ns =
      T.callR (Core.KeyVal q γ δ e , Core.Val w γ δ e , λ v u d → Core.KeyVal route (γ , v) (δ , u) (e , d))
        (λ v u d → subst (λ z → T.ProgramR (Core.KeyVal route (γ , v) (δ , u) (e , d))
              (F.execute k (γ , v) (ns , F.reading s site γ v)) (K.execute k (δ , u) (ns , z)))
            (reading s site {γ} {δ} e v u d)
            (executeR k {γ , v} {δ , u} (e , d) (ns , F.reading s site γ v)))
      where module T = J.Trace a {γ} {δ} e
