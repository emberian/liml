{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveQuantifiersWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; idEquiv; invEquiv; equivΠ)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
import ConversionSyntaxHigherArchiveQuantifiers as Q
import ConversionSyntaxHigherArchiveQuantifiersBaseChange as BC
import ConversionSyntaxHigherArchiveQuantifiersFiber as F
import ConversionSyntaxHigherGraft as Graft
import ReflectedRelationBase

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Basis = ReflectedRelationBase.Over Atom Edge using (Ground)
  module Models {m v} (G : Basis.Ground m) (H : Basis.Ground v) where
    module Old = Q.Over.Models.Old Atom Edge G H using (Prompt; module Tree; Receipt; take; result; program)
    module New = Q.Over.Models.New Atom Edge G H using (Prompt; Receipt; Snapshot; take; result; program)
    module Family (j : Old.Prompt) (k : New.Prompt) where
      private module Base = Graft.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)
      module Compared {e z} (bridge : Base.Bridge e) (V : ∀ {x y} →
          Base.Bridge.WorldR bridge x y → Old.result j x → New.result k y → Type z) where
        private module BR = Base.Bridge bridge using (CommandR)
        module Rel = Q.Over.Models.Family.Compared.Rel Atom Edge G H j k bridge V using (ProgramR; AnswerLifts)
        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          module With (offer : ∀ {x y s c t} (o : BR.CommandR {x} {y} s c t)
                    (ans : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o ans)) where
            module A = Q.Over.Models.Family.Compared.At.With Atom Edge G H j k bridge V d n offer
              using (X; Y; Origins; Some; Every; promote)
            private
              module Match = F.Over.Models.Family.Compared.At.With Atom Edge G H j k bridge V d n offer using (origins-fiber)
              present : ∀ β → A.Origins β ≃ fiber A.promote β
              present β = Match.origins-fiber (New.take k n β)

            some-fiber : ∀ {p} (P : A.X → Type p) (β : A.Y) → A.Some P β ≃ BC.Some A.promote P β
            some-fiber P β = Σ-cong-equiv (present β) (λ _ → idEquiv _)
            every-fiber : ∀ {p} (P : A.X → Type p) (β : A.Y) → A.Every P β ≃ BC.Every A.promote P β
            every-fiber P β = equivΠ (present β) (λ _ → idEquiv _)

            -- A spatial window, another vat's view, or any other observation
            -- space can select archived prefixes via a map of arbitrary types.
            -- A point of its pullback includes the comparison path to that cut.
            module Probe {c} {Z : Type c} (g : Z → A.Y) where
              module Window = BC.Along.Change A.promote g
                using (Square; to-source; to-context; commute; cone; compare; some-base-change; every-base-change)
              histories : (Σ[ z ∈ Z ] A.Origins (g z)) ≃ Window.Square
              histories = Σ-cong-equiv-snd (λ z → present (g z))

              seam : (z : Z) → A.Origins (g z) ≃ fiber Window.to-context z
              seam z = present (g z) ∙ₑ Window.compare z

              -- A client may use the residual comparison itself, including
              -- the path from the witness's stored window to the chosen z.
              some-witnesses : ∀ {p} (z : Z) (P : fiber Window.to-context z → Type p) →
                (Σ[ o ∈ A.Origins (g z) ] P (seam z .fst o)) ≃ Σ (fiber Window.to-context z) P
              some-witnesses z P = Σ-cong-equiv-fst {B = P} (seam z)
              every-witness : ∀ {p} (z : Z) (P : fiber Window.to-context z → Type p) →
                ((o : A.Origins (g z)) → P (seam z .fst o)) ≃ ((b : fiber Window.to-context z) → P b)
              every-witness z P = equivΠ {B' = P} (seam z) (λ _ → idEquiv _)

              some : ∀ {p} (P : A.X → Type p) (z : Z) →
                A.Some P (g z) ≃ BC.Some Window.to-context (λ u → P (Window.to-source u)) z
              some P z = some-fiber P (g z) ∙ₑ Window.some-base-change P z
              every : ∀ {p} (P : A.X → Type p) (z : Z) →
                A.Every P (g z) ≃ BC.Every Window.to-context (λ u → P (Window.to-source u)) z
              every P z = every-fiber P (g z) ∙ₑ Window.every-base-change P z

            -- Here the observation can read the actual target snapshot and
            -- return any evidence type. A particular witness is transported
            -- back along the path certified by each whole-machine graft.
            module Observed {c} (Observation : New.Snapshot k n → Type c) where
              Seen : A.Y → Type c
              Seen β = Observation (New.take k n β)
              module C = BC.Along.Condition A.promote Seen
                using (Marked; Evidence; mark; source; condition-some; condition-every; collect-some; collect-every)

              restrict : ∀ β → Seen β → A.Origins β → C.Marked
              restrict β q o = C.source β q (present β .fst o)

              some : ∀ {p} (P : C.Marked → Type p) β (q : Seen β) →
                BC.Some C.mark P (β , q) ≃ (Σ[ o ∈ A.Origins β ] P (restrict β q o))
              some P β q = C.condition-some P β q ∙ₑ
                invEquiv (Σ-cong-equiv-fst {B = λ u → P (C.source β q u)} (present β))

              every : ∀ {p} (P : C.Marked → Type p) β (q : Seen β) →
                BC.Every C.mark P (β , q) ≃ ((o : A.Origins β) → P (restrict β q o))
              every P β q = C.condition-every P β q ∙ₑ
                invEquiv (equivΠ {B' = λ u → P (C.source β q u)} (present β) (λ _ → idEquiv _))

              all-observations : ∀ {p} (P : C.Marked → Type p) (β : A.Y) →
                A.Every (λ α → (s : Seen (A.promote α)) → P (α , s)) β ≃
                ((q : Seen β) → BC.Every C.mark P (β , q))
              all-observations P β = every-fiber _ β ∙ₑ C.collect-every P β

              some-observation : ∀ {p} (P : C.Marked → Type p) (β : A.Y) →
                A.Some (λ α → Σ[ s ∈ Seen (A.promote α) ] P (α , s)) β ≃
                (Σ[ q ∈ Seen β ] BC.Some C.mark P (β , q))
              some-observation P β = some-fiber _ β ∙ₑ C.collect-some P β
