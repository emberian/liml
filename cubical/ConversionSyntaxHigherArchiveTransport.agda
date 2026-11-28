{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchiveTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigherArchive

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module A = ConversionSyntaxHigherArchive.Over Atom Edge

  module At {m} (G : A.Cap.P.O.Ground m) where
    module P = A.At G
    open P
    module Origin {j k : Prompt} (n : ℕ) (p : j ≡ k) (s : Snapshot j n) where
      landed = redirect p s
      frame-path : PathP (λ i → Snapshot (p i) n) s landed
      frame-path = subst-filler (λ j → Snapshot j n) p s
      receipt-path : PathP (λ i → Receipt (p i) n) (Snapshot.prefix s) (Snapshot.prefix landed)
      receipt-path i = Snapshot.prefix (frame-path i)
      cut-path : reached j n (Snapshot.prefix s) ≡ reached k n (Snapshot.prefix landed)
      cut-path i = reached (p i) n (receipt-path i)
      machine-path : PathP (λ i → VM.C.Image (result (p i)) (cut-path i))
        (Snapshot.machine s) (Snapshot.machine landed)
      machine-path i = Snapshot.machine (frame-path i)
      reload-square : PathP (λ i → VM.resume (machine-path i) ≡ pending (p i) n (receipt-path i))
        (Snapshot.reload s) (Snapshot.reload landed)
      reload-square i = Snapshot.reload (frame-path i)
      -- Packed proves what origin and which receipt supplied this
      -- machine even after a client existentially hides that origin.
      packed-path : PathP (λ i → Packed (result (p i))) (pack j n refl s) (pack k n refl landed)
      packed-path i = pack (p i) n refl (frame-path i)
      open-path : PathP (λ i → Running (result (p i)))
        (open-image (pack j n refl s)) (open-image (pack k n refl landed))
      open-path i = open-image (packed-path i)

    -- Normalize authored move compositions at the evaluator, retaining
    -- the specified composite as a path in the space of origins.
    module Moves {j k h : Prompt} (n : ℕ) (p : j ≡ k) (q : k ≡ h) where
      composeᵐ directᵐ : T.Term L.ε (L.ground (archive j n) L.⇒ L.ground (archive h n))
      composeᵐ = T.lam (T.app (T.con (moveᵒ n q)) (T.app (T.con (moveᵒ n p)) (T.var L.top)))
      directᵐ = T.con (moveᵒ n (p ∙ q))
      agree : evaluate directᵐ ≡ evaluate composeᵐ
      agree = funExt (substComposite (λ j → Snapshot j n) p q)

      -- The comparison also carries the actual receipt determining the
      -- residual. It can be applied to *any* consumer of archived frames.
      observed : ∀ {A : L.Sort} (observe : T.Term L.ε (L.ground (archive h n) L.⇒ A)) (s : Snapshot j n)
        → evaluate observe (evaluate directᵐ s) ≡ evaluate observe (evaluate composeᵐ s)
      observed observe s = cong (evaluate observe) (funExt⁻ agree s)
