{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigherCapture

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Cap = ConversionSyntaxHigherCapture.Over Atom Edge
  module H = Cap.H
  module S = H.S

  module At {m} (G : Cap.P.O.Ground m) where
    module C = Cap.At G
    module M = C.M
    module VM = C.V
    module Tree = C.S.Tree
    module Cut = VM.Cuts
    u = ℓ-max ℓ (ℓ-suc m)

    -- An origin contains the reusable authored value AND this launching
    -- environment. A receipt chooses one actual branch at that origin.
    data Prompt : Type u where
      launch : ∀ {Γ x a} → H.T.Term H.L.ε (H.Pg Γ x a) → M.Env Γ → Prompt

    result : Prompt → Tree.World → Type m
    result (launch {a = a} _ γ) z = M.El a (γ , z)
    start : Prompt → Tree.World
    start (launch {x = x} _ γ) = M.val-key x γ
    program : (j : Prompt) → Tree.Program (result j) (start j)
    program (launch t γ) = C.Receiving.run γ t
    Receipt : Prompt → ℕ → Type m
    Receipt j n = Cut.Trace n (program j)
    reached : ∀ j n → Receipt j n → Tree.World
    reached j n α = fst (Cut.after n (program j) α)
    pending : ∀ j n (α : Receipt j n) → Tree.Program (result j) (reached j n α)
    pending j n α = snd (Cut.after n (program j) α)

    record Snapshot (j : Prompt) (n : ℕ) : Type u where
      constructor frame
      field
        prefix : Receipt j n
        machine : VM.C.Image (result j) (reached j n prefix)
        reload : VM.resume machine ≡ pending j n prefix
    open Snapshot

    take : (j : Prompt) (n : ℕ) → Receipt j n → Snapshot j n
    take j n α .prefix = α
    take (launch t γ) n α .machine = C.Receiving.Save.image γ t n α
    take (launch t γ) n α .reload = C.Receiving.Save.reload γ t n α

    -- Opening the existential still gives the exact source, prefix,
    -- machine instructions and result-family identification.
    record Packed (B : Tree.World → Type m) : Type u where
      constructor pack
      field
        origin : Prompt
        count : ℕ
        align : result origin ≡ B
        snapshot : Snapshot origin count

    Running : (Tree.World → Type m) → Type m
    Running B = Σ[ z ∈ Tree.World ] Tree.Program B z

    open-image : ∀ {B} → Packed B → Running B
    open-image (pack j n eq snap) =
      subst Running eq (reached j n (prefix snap) , VM.resume (machine snap))

    open-prefix : ∀ {B} → Packed B → Running B
    open-prefix (pack j n eq snap) = subst Running eq (Cut.after n (program j) (prefix snap))

    authentic : ∀ {B} (snap : Packed B) → open-image snap ≡ open-prefix snap
    authentic (pack j n eq snap) = cong (subst Running eq)
      (λ i → reached j n (prefix snap) , reload snap i)

    -- The path on the prompt carries its launching row, authored program
    -- and result family together. A growing fiber can also be related
    -- externally through actual matched receipts.
    redirect : ∀ {j k n} → j ≡ k → Snapshot j n → Snapshot k n
    redirect {n = n} p = subst (λ j → Snapshot j n) p

    data Base : Type u where
      receipt archive : Prompt → ℕ → Base
      packed running : (Tree.World → Type m) → Base
    module L = ConversionLambda.Over Base
    open L using (ground; _⇒_)

    data Op : L.Sort → Type u where
      seenᵒ : ∀ j n → Receipt j n → Op (ground (receipt j n))
      saveᵒ : ∀ j n → Op (ground (receipt j n) ⇒ ground (archive j n))
      prefixᵒ : ∀ j n → Op (ground (archive j n) ⇒ ground (receipt j n))
      packᵒ : ∀ j n → Op (ground (archive j n) ⇒ ground (packed (result j)))
      moveᵒ : ∀ {j k} n → j ≡ k → Op (ground (archive j n) ⇒ ground (archive k n))
      resumeᵒ : ∀ B → Op (ground (packed B) ⇒ ground (running B))

    module T = L.Language Op
    module I = ConversionLambdaInterpretation.For Base Op

    Value : Base → Type u
    Value (receipt j n) = Lift {j = u} (Receipt j n)
    Value (archive j n) = Snapshot j n
    Value (packed B) = Packed B
    Value (running B) = Lift {j = u} (Running B)

    actual : ∀ {A} → Op A → I.Val Value A
    actual (seenᵒ j n α) = lift α
    actual (saveᵒ j n) = λ α → take j n (lower α)
    actual (prefixᵒ j n) = λ snap → lift (prefix snap)
    actual (packᵒ j n) = pack j n refl
    actual (moveᵒ n p) = redirect p
    actual (resumeᵒ B) = λ snap → lift (open-image snap)

    module Eval = I.Model Value actual

    evaluate : ∀ {A} → T.Term L.ε A → I.Val Value A
    evaluate t = Eval.eval t tt*

    resume-saved : ∀ {j n Ξ} → T.Term Ξ (ground (receipt j n)) → T.Term Ξ (ground (running (result j)))
    resume-saved {j} {n} r = T.app (T.con (resumeᵒ (result j)))
      (T.app (T.con (packᵒ j n)) (T.app (T.con (saveᵒ j n)) r))

    save-resumes : ∀ j n (α : Receipt j n)
      → lower (evaluate (resume-saved (T.con (seenᵒ j n α)))) ≡ Cut.after n (program j) α
    save-resumes j n α = authentic (pack j n refl (take j n α))
      ∙ substRefl {B = Running} (Cut.after n (program j) α)
