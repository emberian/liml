{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherGraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd; Σ-cong-equiv-snd)
import ConversionSyntaxHigherArchive
import ConversionSyntaxReplayPrefix

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module A = ConversionSyntaxHigherArchive.Over Atom Edge
  module Models {m v} (G : A.Cap.P.O.Ground m) (H : A.Cap.P.O.Ground v) where
    module Old = A.At G
    module New = A.At H

    module Family (j : Old.Prompt) (k : New.Prompt) where
      module Zip = ConversionSyntaxReplayPrefix.Between (Old.C.S.Source.signature) (New.C.S.Source.signature)
      module Base = Zip.Base

      module Compared {e z} (B : Base.Bridge e)
          (ValueR : ∀ {x y} → Base.Bridge.WorldR B x y → Old.result j x → New.result k y → Type z) where
        module Rel = Base.Lifted B ValueR
        module X = Zip.Lifted B ValueR
        module BR = Base.Bridge B

        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          private
            oldPre = Old.Snapshot.prefix {j} {n}
            newPre = New.Snapshot.prefix {k} {n}

          module AtPair (a : Old.Snapshot j n) (b : New.Snapshot k n) where
            Pair = X.PrefixR n d (oldPre a) (newPre b)

            -- The requested comparison includes the whole residual
            -- machine behavior and the square to both original receipts.
            -- A comparison at each machine may have nontrivial paths.
            Law : (h : Pair) → I → Type _
            Law h i = Rel.ProgramR (X.cutR n d (oldPre a) (newPre b) h)
              (Old.Snapshot.reload a i) (New.Snapshot.reload b i)

            account = X.residualR n d (oldPre a) (newPre b)
            Tail : Pair → Type _
            Tail h = singlP (λ i → Law h (~ i)) (account h)
            tails : (h : Pair) → isContr (Tail h)
            tails h = isContrSinglP (λ i → Law h (~ i)) (account h)

          Graft : Old.Snapshot j n → New.Snapshot k n → Type _
          Graft a b = Σ (AtPair.Pair a b) (AtPair.Tail a b)

          prefix-only : ∀ a b → Graft a b ≃ AtPair.Pair a b
          prefix-only a b = Σ-contractSnd (AtPair.tails a b)

          matched : ∀ {a b} → Graft a b → AtPair.Pair a b
          matched = fst

          remaining : ∀ {a b} (h : Graft a b) → AtPair.Law a b (matched {a} {b} h) i0
          remaining h = fst (snd h)

          -- Canonical origin witnesses quantify over earlier receipts.
          -- Different compiled representations of an extensionally equal
          -- machine need not be interchangeable as data.
          Origins : New.Snapshot k n → Type _
          Origins b = Σ[ α ∈ Old.Receipt j n ] Graft (Old.take j n α) b

          origins : (b : New.Snapshot k n) → Origins b ≃
            (Σ[ α ∈ Old.Receipt j n ] X.PrefixR n d α (newPre b))
          origins b = Σ-cong-equiv-snd (λ α → prefix-only (Old.take j n α) b)

          recover : (b : New.Snapshot k n) → (Σ[ α ∈ Old.Receipt j n ] X.PrefixR n d α (newPre b))
            → Σ[ a ∈ Old.Snapshot j n ] Graft a b
          recover b (α , h) = Old.take j n α , invEq (prefix-only (Old.take j n α) b) h

          module Forward (offer : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f)
              (v : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o v)) where

            next-prefix : (a : Old.Snapshot j n) → X.PrefixLifts n d (oldPre a)
            next-prefix a = fst (X.unique-prefix offer n d (oldPre a))

            grow : Old.Snapshot j n → New.Snapshot k n
            grow a = New.take k n (fst (next-prefix a))

            grows : (a : Old.Snapshot j n) → Graft a (grow a)
            grows a = invEq (prefix-only a (grow a)) (snd (next-prefix a))

            unique : (a : Old.Snapshot j n) →
              isContr (Σ[ β ∈ New.Receipt k n ] Graft a (New.take k n β))
            unique a = isOfHLevelRespectEquiv 0
              (Cubical.Foundations.Equiv.invEquiv
                (Σ-cong-equiv-snd (λ β → prefix-only a (New.take k n β))))
              (X.unique-prefix offer n d (oldPre a))
