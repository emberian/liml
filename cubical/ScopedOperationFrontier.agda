{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber; equivΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Sum.Base using (inr)
import ResidentProtocol as RP
import HandlerFrontier as HF
import ScopedOperation as SO

module Checkpoint {w c r} (S : RP.Signature w c r) where
  module P = RP.Protocol S
  module C = HF.Checkpoints S

  module At {a x} {A : P.World → Type a} (method : P.Program A x)
            (n : ℕ) (s : C.Trace n method) where
    remaining = snd (C.after n method s)
    Suffix = P.Play remaining

    module Caller {b q} {B : P.World → Type b}
                  (k : (z : P.World) → A z → P.Program B z)
                  (Q : Σ P.World B → Type q) where
      private module W = C.Pending k

      -- Prefix equality is retained in the fiber, even when replies
      -- admit nontrivial paths. A final cut can carry further evidence.
      Archived = fiber (λ (u : C.Obs (P.bind method k) Q) → W.inspect n method (fst u)) s
      Branch : Suffix → Type _
      Branch d = C.Obs (k (P.end remaining d) (P.value remaining d)) Q

      split : Archived ≃ Σ Suffix Branch
      split = W.observed-completions n method s Q ∙ₑ invEquiv (C.Subsequent.pasting k Q remaining)

      receipt : Archived → Suffix
      receipt u = fst (fst split u)

      -- Restricting to the one completed method history leaves precisely
      -- the executions of its waiting caller, including the final proof.
      at-receipt : (d : Suffix) → fiber receipt d ≃ Branch d
      at-receipt d = Σ-cong-equiv-fst {B = λ v → fst v ≡ d} split ∙ₑ
        invEquiv (fiberProjEquiv Suffix Branch d)

    module Edit {b b′ q q′} {B : P.World → Type b} {B′ : P.World → Type b′}
                (k : (z : P.World) → A z → P.Program B z) (Q : Σ P.World B → Type q)
                (k′ : (z : P.World) → A z → P.Program B′ z) (Q′ : Σ P.World B′ → Type q′) where
      module Old = Caller k Q
      module New = Caller k′ Q′

      -- For one actual archived execution, a replacement can only use
      -- caller runs following that same complete method receipt.
      rejoin : (u : Old.Archived) → fiber New.receipt (Old.receipt u) ≃ New.Branch (Old.receipt u)
      rejoin u = New.at-receipt (Old.receipt u)

      -- Uniformly editing all archived runs is equivalent to an editor
      -- for each still-reachable method suffix. Old and new callers can
      -- have different answer types, terminal cuts and evidence demands.
      editors : ((u : Old.Archived) → fiber New.receipt (Old.receipt u)) ≃
        ((d : Suffix) → Old.Branch d → New.Branch d)
      editors = equivΠ {B' = λ t → New.Branch (fst t)} Old.split rejoin ∙ₑ
        isoToEquiv (iso (λ g d t → g (d , t)) (λ g t → g (fst t) (snd t))
          (λ _ → refl) (λ _ → refl))

      -- An interface can instead expose selected fields of either whole
      -- archive. A label may measure the suffix or the caller's own run.
      module Observe {j} (J : Type j) (old : Old.Archived → J) (new : New.Archived → J) where
        Same = (v : J) → fiber old v ≃ fiber new v

        sufficient : Same → ∀ {l} (T : J → Type l) →
          (Σ[ u ∈ Old.Archived ] T (old u)) ≃ (Σ[ u ∈ New.Archived ] T (new u))
        sufficient same T = HF.partitionBy old T ∙ₑ
          Σ-cong-equiv-snd (λ v → Σ-cong-equiv-fst {B = λ _ → T v} (same v)) ∙ₑ
          invEquiv (HF.partitionBy new T)

        necessary : ((T : J → Type j) →
          (Σ[ u ∈ Old.Archived ] T (old u)) ≃ (Σ[ u ∈ New.Archived ] T (new u))) → Same
        necessary tests v = tests (λ j → j ≡ v)

module One {ℓ} (S : RP.Signature ℓ ℓ ℓ) (op : SO.Operation (RP.Signature.World S)) where
  module O = SO.One S op
  module P = O.P
  module E = O.E
  module C = HF.Checkpoints S

  module Call (m : O.Method) (w : P.World) (a : SO.Operation.Arg op w) where
    method = m w a

    Tail : ∀ {b} (B : P.World → Type b) → Type _
    Tail B = (v : SO.View op w a) → E.Program B (E.next w (inr a) v)

    run : ∀ {b} {B : P.World → Type b} → Tail B → P.Program B w
    run k = O.close m (E.call (inr a) k)

    continue : ∀ {b} {B : P.World → Type b} → Tail B →
      (z : P.World) → SO.atEnd op w a z → P.Program B z
    continue k z rr = P.move (fst (snd rr)) (O.close m (k (z , rr)))

    -- This lexical caller returns everything the declaration exposes:
    -- actual world, reply, clock path, and proof of its law.
    report : Tail (λ _ → SO.View op w a)
    report v = E.ret v

    private
      move-constant : ∀ {i} {D : Type i} {x z} (p : x ≡ z) (v : D) →
        P.move {A = λ _ → D} p (P.ret v) ≡ P.ret v
      move-constant {D = D} {x} p v = J
        (λ z p → P.move {A = λ _ → D} p (P.ret v) ≡ P.ret v)
        (substRefl {B = P.Program (λ _ → D)} (P.ret {x = x} v)) p

      test : SO.View op w a → Σ P.World (λ _ → SO.View op w a) → Type _
      test v out = snd out ≡ v

      read-report : (z : P.World) (rr : SO.atEnd op w a z) (v : SO.View op w a) →
        C.Obs (continue report z rr) (test v) ≃ ((z , rr) ≡ v)
      read-report z rr v =
        pathToEquiv (cong (λ t → C.Obs t (test v)) (move-constant (fst (snd rr)) (z , rr))) ∙ₑ
        isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl))

      probe : ∀ {x} (p : P.Program (SO.atEnd op w a) x) (v : SO.View op w a) →
        fiber (C.readAt p) v ≃ C.Obs (P.bind p (continue report)) (test v)
      probe p v = Σ-cong-equiv-snd (λ d → invEquiv (read-report (P.end p d) (P.value p d) v))
        ∙ₑ C.Subsequent.pasting (continue report) (test v) p

    module Saved (n : ℕ) (s : C.Trace n method) where
      module K = Checkpoint.At S method n s

      handoff : K.Suffix → SO.View op w a
      handoff d = P.end K.remaining d , P.value K.remaining d

      module Read {b q} {B : P.World → Type b} (k : Tail B) (Q : Σ P.World B → Type q) where
        module W = C.Pending (continue k)
        module H = K.Caller (continue k) Q

        replay : P.Play (P.bind K.remaining (continue k)) → P.Play (run k)
        replay t = W.replay n method (s , t)

        replay-result : (t : P.Play (P.bind K.remaining (continue k))) →
          C.readAt (run k) (replay t) ≡ C.readAt (P.bind K.remaining (continue k)) t
        replay-result t = W.replay-result n method s t

        -- The path and law in the captured result are visible to k.
        -- Its compiled program is then moved along that particular path.
        split : fiber (λ (u : C.Obs (run k) Q) → W.inspect n method (fst u)) s ≃
          (Σ[ d ∈ K.Suffix ] C.Obs (P.move (fst (snd (snd (handoff d))))
            (O.close m (k (handoff d)))) Q)
        split = H.split

      module Edit {b b′ q q′} {B : P.World → Type b} {B′ : P.World → Type b′}
                  (k : Tail B) (Q : Σ P.World B → Type q)
                  (k′ : Tail B′) (Q′ : Σ P.World B′ → Type q′) =
        K.Edit (continue k) Q (continue k′) Q′

      -- Replace just the unfinished method, even at another current
      -- world. One written caller with endpoint equality observations
      -- already detects every discrepancy in the exposed handoff fiber.
      module Regraft {z} (donor : P.Program (SO.atEnd op w a) z) where
        module R = C.Boundary.Replace (SO.atEnd op w a) K.remaining donor

        preserves : R.Same → ∀ {b q} {B : P.World → Type b} (k : Tail B) (Q : Σ P.World B → Type q) →
          Read.H.Archived k Q ≃ C.Obs (P.bind donor (continue k)) Q
        preserves same k Q = Read.W.observed-completions k Q n method s Q
                               ∙ₑ R.contextual same (continue k) Q

        detected : ((v : SO.View op w a) →
          Read.H.Archived report (λ out → snd out ≡ v) ≃
          C.Obs (P.bind donor (continue report)) (λ out → snd out ≡ v)) → R.Same
        detected h v = probe K.remaining v
          ∙ₑ invEquiv (Read.W.observed-completions report (test v) n method s (test v))
          ∙ₑ h v ∙ₑ invEquiv (probe donor v)

    module Whole {b q} {B : P.World → Type b} (k : Tail B) (Q : Σ P.World B → Type q) where
      private module W = C.Pending (continue k)

      snapshot : (n : ℕ) → C.Obs (run k) Q ≃
        (Σ[ s ∈ C.Trace n method ] Σ[ d ∈ Saved.K.Suffix n s ]
          C.Obs (P.move (fst (snd (snd (Saved.handoff n s d))))
            (O.close m (k (Saved.handoff n s d)))) Q)
      snapshot n = W.observations n method Q ∙ₑ
        Σ-cong-equiv-snd (λ s → invEquiv (C.Subsequent.pasting (continue k) Q (Saved.K.remaining n s)))

      capture-twice : (n m : ℕ) (u : P.Play (run k)) →
        fst (C.refine n m method) (W.inspect (n + m) method u) ≡
          let s , t = W.suspend n method u in s , W.inspect m (snd (C.after n method s)) t
      capture-twice n m u = W.capture-twice n m method u
