{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveQuantifiersFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst; Σ-cong-equiv-snd; fiberProjEquiv)
import ConversionSyntaxHigherGraft as Archive
import ReflectedRelationBase

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Geometry = ReflectedRelationBase.Over Atom Edge using (Ground)
  module Models {m v} (G : Geometry.Ground m) (H : Geometry.Ground v) where
    module Old = Archive.Over.Models.Old Atom Edge G H using (Prompt; module Tree; Receipt; Snapshot; take; result; program)
    module New = Archive.Over.Models.New Atom Edge G H using (Prompt; Receipt; Snapshot; module Snapshot; take; result; program)

    module Family (j : Old.Prompt) (k : New.Prompt) where
      private module Base = Archive.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)
      module Compared {e z} (bridge : Base.Bridge e) (V : ∀ {x y} →
          Base.Bridge.WorldR bridge x y → Old.result j x → New.result k y → Type z) where
        private module BR = Base.Bridge bridge using (CommandR)
        module Rel = Archive.Over.Models.Family.Compared.Rel Atom Edge G H j k bridge V using (ProgramR; AnswerLifts)
        private module X = Archive.Over.Models.Family.Compared.X Atom Edge G H j k bridge V using (PrefixR; unique-prefix)

        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          module Cut = Archive.Over.Models.Family.Compared.At Atom Edge G H j k bridge V d n using (Graft; Origins; prefix-only; module Forward)

          module With (offer : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f)
                         (v : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o v)) where
            private module Forward = Cut.Forward offer using (next-prefix)

            promote : Old.Receipt j n → New.Receipt k n
            promote α = Forward.next-prefix (Old.take j n α) .fst

            -- Fix a target image, including its particular reloaded program.
            -- A graft to it is exactly a path from the replayed prefix to the
            -- prefix it carries. The fiber over a fixed target may have loops.
            matched-snapshot : (α : Old.Receipt j n) (b : New.Snapshot k n) →
              Cut.Graft (Old.take j n α) b ≃ (promote α ≡ New.Snapshot.prefix b)
            matched-snapshot α b = Cut.prefix-only (Old.take j n α) b
              ∙ₑ fiberProjEquiv (New.Receipt k n) (X.PrefixR n d α) (New.Snapshot.prefix b)
              ∙ₑ Σ-contractFst {B = λ t → fst t ≡ New.Snapshot.prefix b} (X.unique-prefix offer n d α)

            matched-path : (α : Old.Receipt j n) (β : New.Receipt k n) →
              Cut.Graft (Old.take j n α) (New.take k n β) ≃ (promote α ≡ β)
            matched-path α β = matched-snapshot α (New.take k n β)

            -- Moving the proposed receipt appends its path to the recorded
            -- match. This law still sees target loops when β and β′ coincide.
            shift-target : (α : Old.Receipt j n) {β β′ : New.Receipt k n} (p : β ≡ β′)
              (h : Cut.Graft (Old.take j n α) (New.take k n β)) →
              matched-path α β′ .fst (subst (λ b → Cut.Graft (Old.take j n α) (New.take k n b)) p h)
                ≡ matched-path α β .fst h ∙ p
            shift-target α {β} {β′} p h = cong fst
              (isPropSinglP {A = λ i → promote α ≡ p i} {a = matched-path α β .fst h}
                (_ , λ i → matched-path α (p i) .fst
                         (subst-filler (λ b → Cut.Graft (Old.take j n α) (New.take k n b)) p h i))
                (_ , compPath-filler (matched-path α β .fst h) p))

            squares : (α : Old.Receipt j n) (β : New.Receipt k n)
              (h h′ : Cut.Graft (Old.take j n α) (New.take k n β)) →
              (h ≡ h′) ≃ (matched-path α β .fst h ≡ matched-path α β .fst h′)
            squares α β h h′ = congEquiv (matched-path α β)

            -- Origins keep the old receipt as well as the identification.
            -- Hence the classification also applies to a target image whose
            -- machine was supplied independently of the canonical constructor.
            origins-fiber : (b : New.Snapshot k n) → Cut.Origins b ≃ fiber promote (New.Snapshot.prefix b)
            origins-fiber b = Σ-cong-equiv-snd (λ α → matched-snapshot α b)
