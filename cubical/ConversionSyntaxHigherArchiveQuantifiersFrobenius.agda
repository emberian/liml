{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveQuantifiersFrobenius where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
import ConversionSyntaxHigherArchiveQuantifiers as Adj
import ConversionSyntaxHigherArchiveQuantifiersFiber as Path
import ConversionSyntaxHigherGraft as Graft
import ReflectedRelationBase

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Geometry = ReflectedRelationBase.Over Atom Edge using (Ground)
  module Models {m v} (G : Geometry.Ground m) (H : Geometry.Ground v) where
    module Old = Adj.Over.Models.Old Atom Edge G H using (Prompt; module Tree; Receipt; result; program)
    module New = Adj.Over.Models.New Atom Edge G H using (Prompt; Receipt; result; program)
    module Family (j : Old.Prompt) (k : New.Prompt) where
      private module Base = Graft.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)
      module Compared {e z} (bridge : Base.Bridge e) (V : ∀ {x y} →
          Base.Bridge.WorldR bridge x y → Old.result j x → New.result k y → Type z) where
        private module BR = Base.Bridge bridge using (CommandR)
        module Rel = Adj.Over.Models.Family.Compared.Rel Atom Edge G H j k bridge V using (ProgramR; AnswerLifts)
        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          module With (offer : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f)
                         (v : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o v)) where
            open Adj.Over.Models.Family.Compared.At.With Atom Edge G H j k bridge V d n offer
              using (X; Y; Origins; Some; Every; Pull)
            private module Witness = Path.Over.Models.Family.Compared.At.With Atom Edge G H j k bridge V d n offer using (matched-path)

            -- The origin supplies a particular graft. Its path moves Q's
            -- proof objects and can act nontrivially even at a fixed receipt.
            target-evidence : ∀ {q} (Q : Y → Type q) (β : Y) (o : Origins β) →
              Pull Q (fst o) ≃ Q β
            target-evidence Q β (α , h) = pathToEquiv (cong Q (Witness.matched-path α β .fst h))

            -- Moving Q across Some retains the old receipt, graft and P
            -- evidence. Only the target-dependent evidence changes fiber.
            frobenius : ∀ {p q} (P : X → Type p) (Q : Y → Type q) (β : Y) →
              Some (λ α → P α × Pull Q α) β ≃ (Some P β × Q β)
            frobenius P Q β = isoToEquiv (iso
              (λ { (o , a , t) → (o , a) , move o .fst t })
              (λ { ((o , a) , t) → o , a , invEq (move o) t })
              (λ { ((o , a) , t) i → (o , a) , secEq (move o) t i })
              (λ { (o , a , t) i → o , a , retEq (move o) t i }))
              where move = target-evidence Q β

            -- A single proof of Q at the target supplies the input to
            -- every old method, by running the particular graft backwards.
            every-implication : ∀ {p q} (P : X → Type p) (Q : Y → Type q) (β : Y) →
              Every (λ α → Pull Q α → P α) β ≃ (Q β → Every P β)
            every-implication P Q β = isoToEquiv (iso
              (λ f t o → f o (invEq (move o) t))
              (λ f o t → f (move o .fst t) o)
              (λ f i t o → f (secEq (move o) t i) o)
              (λ f i o t → f o (retEq (move o) t i)))
              where move = target-evidence Q β

            -- At a receipt with no predecessor the existential cannot
            -- supply a witness, and all universal evidence is unique.
            module WithoutOrigin (β : Y) (absent : Origins β → ⊥) where
              some-empty : ∀ {p} (P : X → Type p) → Some P β ≃ ⊥
              some-empty P = isoToEquiv (iso (λ x → absent (fst x)) Empty.rec
                (λ ()) (λ x → Empty.rec (absent (fst x))))

              every-unique : ∀ {p} (P : X → Type p) → isContr (Every P β)
              every-unique P = (λ o → Empty.rec (absent o)) , λ f → funExt (λ o → Empty.rec (absent o))
