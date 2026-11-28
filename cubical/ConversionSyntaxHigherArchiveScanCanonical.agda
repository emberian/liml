{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveScanCanonical where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod; invEquiv)
open import Cubical.Foundations.HLevels using (Π-contractDom)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; ΣPath≃PathΣ)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)

open import Cubical.Data.Nat.Base using (ℕ)
import ConversionSyntaxHigherGraft as Saved
import ReflectedRelationBase

module Graph {a b g} {A : Type a} {B : Type b} (G : A → B → Type g)
             (unique : (α : A) → isContr (Σ B (G α))) where
  Inherited = Σ[ β ∈ B ] Σ[ α ∈ A ] G α β

  canonical : A → Inherited
  canonical α = fst (fst (unique α)) , α , snd (fst (unique α))

  -- The contraction carries the target receipt and its particular graft
  -- simultaneously. A path of endpoints alone would not fill this square.
  presentation : A ≃ Inherited
  presentation = isoToEquiv (iso canonical (λ u → fst (snd u)) onto (λ _ → refl))
    where
    onto : (u : Inherited) → canonical (fst (snd u)) ≡ u
    onto (β , α , h) i = let v = unique α .snd (β , h) i in fst v , α , snd v

  paths : (α α′ : A) → (α ≡ α′) ≃
    (Σ[ p ∈ (fst (canonical α) ≡ fst (canonical α′)) ]
      PathP (λ i → Σ[ a ∈ A ] G a (p i)) (snd (canonical α)) (snd (canonical α′)))
  paths α α′ = congEquiv presentation ∙ₑ invEquiv ΣPath≃PathΣ

  dependent-some : ∀ {q} (Q : Inherited → Type q) →
                   Σ Inherited Q ≃ (Σ[ α ∈ A ] Q (canonical α))
  dependent-some Q = invEquiv (Σ-cong-equiv-fst {B = Q} presentation)

  dependent-every : ∀ {q} (Q : Inherited → Type q) →
                    ((u : Inherited) → Q u) ≃ ((α : A) → Q (canonical α))
  dependent-every Q = curry ∙ₑ equivΠCod (λ α → Π-contractDom {B = Seen α} (unique α))
    where
    Seen : (α : A) → Σ B (G α) → Type _
    Seen α (β , h) = Q (β , α , h)

    curry : ((u : Inherited) → Q u) ≃ ((α : A) (v : Σ B (G α)) → Seen α v)
    curry = isoToEquiv (iso
      (λ f α v → f (v .fst , α , v .snd))
      (λ f → λ { (β , α , h) → f α (β , h) }) (λ _ → refl) (λ _ → refl))

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Geometry = ReflectedRelationBase.Over Atom Edge using (Ground)
  module Models {m v} (G : Geometry.Ground m) (H : Geometry.Ground v) where
    module Old = Saved.Over.Models.Old Atom Edge G H using (Prompt; module Tree; Receipt; take; result; program)
    module New = Saved.Over.Models.New Atom Edge G H using (Prompt; Receipt; take; result; program)

    module Family (j : Old.Prompt) (k : New.Prompt) where
      private module Base = Saved.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)
      module Compared {e z} (bridge : Base.Bridge e) (V : ∀ {x y} →
          Base.Bridge.WorldR bridge x y → Old.result j x → New.result k y → Type z) where
        private module BR = Base.Bridge bridge using (CommandR)
        module Rel = Saved.Over.Models.Family.Compared.Rel Atom Edge G H j k bridge V using (ProgramR; AnswerLifts)
        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          private module Cut = Saved.Over.Models.Family.Compared.At Atom Edge G H j k bridge V d n using (Graft; module Forward)

          module With (offer : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f)
                (v : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o v)) where
            private
              module Forward = Cut.Forward offer using (next-prefix; grows; unique)
              Graft : Old.Receipt j n → New.Receipt k n → Type _
              Graft α β = Cut.Graft (Old.take j n α) (New.take k n β)

            promote : Old.Receipt j n → New.Receipt k n
            promote α = Forward.next-prefix (Old.take j n α) .fst

            private
              -- Center at the actual forward replay of the canonical source.
              unique : (α : Old.Receipt j n) → isContr (Σ (New.Receipt k n) (Graft α))
              unique α = c , isContr→isProp (Forward.unique (Old.take j n α)) c
                where
                c : Σ (New.Receipt k n) (Graft α)
                c = promote α , Forward.grows (Old.take j n α)

              module Presented = Graph Graft unique

            open Presented public using (Inherited; canonical; presentation; paths; dependent-some; dependent-every)

            some : ∀ {q} (Q : New.Receipt k n → Type q) →
              (Σ Inherited (λ i → Q (fst i))) ≃ (Σ[ α ∈ Old.Receipt j n ] Q (promote α))
            some Q = dependent-some (λ i → Q (fst i))

            every : ∀ {q} (Q : New.Receipt k n → Type q) →
              ((i : Inherited) → Q (fst i)) ≃ ((α : Old.Receipt j n) → Q (promote α))
            every Q = dependent-every (λ i → Q (fst i))

            on-canonical : ∀ {q} (Q : New.Receipt k n → Type q)
              (f : (i : Inherited) → Q (fst i)) (α : Old.Receipt j n) →
              every Q .fst f α ≡ f (canonical α)
            on-canonical Q f α = refl
