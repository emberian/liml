{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; idEquiv; equivΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-cong-equiv-fst; ≃-×)
import ConversionSyntaxHigherGraft as Graft
import ConversionSyntaxCompositePrefix as Prefix
import ConversionSyntaxCompositeBridge as Bridge
import ConversionSyntaxCompositeOffer as Offers
import ConversionSyntaxHigherArchive as Archives
import ReflectedRelationBase as Basis

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Grounds = Basis.Over Atom Edge using (Ground)
  module Vats {m n o} (G : Grounds.Ground m) (H : Grounds.Ground n) (K : Grounds.Ground o) where
    module L = Archives.Over.At Atom Edge G using (Prompt; program; start; result; Snapshot; Receipt; take; module Tree; module C)
    module M = Archives.Over.At Atom Edge H using (Prompt; program; start; result; Snapshot; Receipt; take; module C)
    module R = Archives.Over.At Atom Edge K using (Prompt; program; start; result; Snapshot; Receipt; take; module C)

    module Launch (j : L.Prompt) (k : M.Prompt) (l : R.Prompt) where
      private
        S = L.C.S.Source.signature
        T = M.C.S.Source.signature
        U = R.C.S.Source.signature
      module LM = Graft.Over.Models.Family Atom Edge G H j k using (module Base; module Compared)
      module MR = Graft.Over.Models.Family Atom Edge H K k l using (module Base; module Compared)
      module LR = Graft.Over.Models.Family Atom Edge G K j l using (module Base; module Compared)

      module Chart {e f} (b : LM.Base.Bridge e) (c : MR.Base.Bridge f) where
        module BC = Bridge.Chain S T U b c using (bridge; module Results)
        module Growth = Offers.Chain S T U b c using (offer02)
        module B = LM.Base.Bridge b
        module C = MR.Base.Bridge c
        module Results {q r}
          (V : ∀ {x y} → B.WorldR x y → L.result j x → M.result k y → Type q)
          (W : ∀ {y z} → C.WorldR y z → M.result k y → R.result l z → Type r) where
          module Rel = BC.Results V W
          module Leg₁ = LM.Compared b V
          module Leg₂ = MR.Compared c W
          module Both = LR.Compared BC.bridge Rel.ValueR
          module Trace = Prefix.Chain.Results S T U b c V W using (factor)

          module Recorded {s : B.WorldR (L.start j) (M.start k)} {t : C.WorldR (M.start k) (R.start l)}
              (d : Leg₁.Rel.ProgramR s (L.program j) (M.program k))
              (e : Leg₂.Rel.ProgramR t (M.program k) (R.program l)) (depth : ℕ) where
            module F = Leg₁.At d depth
            module J = Leg₂.At e depth
            module Z = Both.At (Rel.fuse d e) depth

            -- The intermediate receipt can come from a paused execution.
            -- Both comparisons speak about the very same middle image.
            legs : (a : L.Snapshot j depth) (z : R.Snapshot l depth) → Z.Graft a z ≃
              (Σ[ β ∈ M.Receipt k depth ]
                (F.Graft a (M.take k depth β) × J.Graft (M.take k depth β) z))
            legs a z = Z.prefix-only a z
              ∙ₑ Trace.factor depth d e (L.Snapshot.prefix a) (R.Snapshot.prefix z)
              ∙ₑ Σ-cong-equiv-snd (λ β → ≃-×
                (invEquiv (F.prefix-only a (M.take k depth β)))
                (invEquiv (J.prefix-only (M.take k depth β) z)))

            module History (z : R.Snapshot l depth) where
              Via : Type _
              Via = Σ[ β ∈ M.Receipt k depth ]
                (J.Graft (M.take k depth β) z × F.Origins (M.take k depth β))

              -- Read history outward from the receiving archive. Every
              -- certificate includes the two real machines' reload squares.
              through-middle : Z.Origins z ≃ Via
              through-middle = Σ-cong-equiv-snd (λ α → legs (L.take j depth α) z)
                ∙ₑ isoToEquiv (iso
                  (λ { (α , β , h , r) → β , r , α , h })
                  (λ { (β , r , α , h) → α , β , h , r })
                  (λ _ → refl) (λ _ → refl))

              some : ∀ {v} (P : Via → Type v) →
                (Σ[ g ∈ Z.Origins z ] P (fst through-middle g)) ≃ Σ Via P
              some P = Σ-cong-equiv-fst {B = P} through-middle

              every : ∀ {v} (P : Via → Type v) →
                ((g : Z.Origins z) → P (fst through-middle g)) ≃
                ((β : M.Receipt k depth) (r : J.Graft (M.take k depth β) z)
                  (α : L.Receipt j depth) (h : F.Graft (L.take j depth α) (M.take k depth β)) →
                  P (β , r , α , h))
              every P = equivΠ through-middle (λ h → idEquiv (P (fst through-middle h)))
                ∙ₑ isoToEquiv (iso (λ f β r α h → f (β , r , α , h))
                  (λ f g → f (fst g) (fst (snd g)) (fst (snd (snd g))) (snd (snd (snd g))))
                  (λ _ → refl) (λ _ → refl))

            module Forward (first : ∀ {x y s c f} (h : B.CommandR {x} {y} s c f)
                  (v : L.Tree.Answer x c) → isContr (Leg₁.Rel.AnswerLifts h v))
                (second : ∀ {y z s c f} (h : C.CommandR {y} {z} s c f)
                  (v : MR.Base.L.Answer y c) → isContr (Leg₂.Rel.AnswerLifts h v)) where
              module One = F.Forward first
              module Two = J.Forward second
              via : L.Snapshot j depth → R.Snapshot l depth
              via a = Two.grow (One.grow a)
              graft : (a : L.Snapshot j depth) → Z.Graft a (via a)
              graft a = invEq (legs a (via a))
                (fst (One.next-prefix a) , One.grows a , Two.grows (One.grow a))

              module Compare (direct : ∀ {x y s c f} (h : Both.BR.CommandR {x} {y} s c f)
                  (v : L.Tree.Answer x c) → isContr (Both.Rel.AnswerLifts h v)) where
                module Direct = Z.Forward direct
                same-receipt-and-square : (a : L.Snapshot j depth) →
                  Path (Σ[ δ ∈ R.Receipt l depth ] Z.Graft a (R.take l depth δ))
                    (fst (Direct.next-prefix a) , Direct.grows a)
                    (fst (Two.next-prefix (One.grow a)) , graft a)
                same-receipt-and-square a = isContr→isProp (Direct.unique a) _ _
                same-image : (a : L.Snapshot j depth) → Direct.grow a ≡ via a
                same-image a = cong (λ p → R.take l depth (fst p)) (same-receipt-and-square a)

                evidence : ∀ {v} (P : R.Snapshot l depth → Type v) (a : L.Snapshot j depth) →
                  P (Direct.grow a) ≃ P (via a)
                evidence P a = pathToEquiv (cong P (same-image a))

              -- Compose the two actual answer-lifting methods, including
              -- their evidence, to obtain the direct chart.
              module Canonical = Compare (Growth.offer02 first second)
