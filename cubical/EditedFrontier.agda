{-# OPTIONS --cubical --safe --guardedness #-}
module EditedFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import HandlerFrontier

private
  regroup : ∀ {a b c} {A : Type a} {B : A → Type b} (C : (x : A) → B x → Type c) →
    (Σ[ v ∈ (Σ A B) ] C (fst v) (snd v)) ≃ (Σ[ x ∈ A ] Σ[ y ∈ B x ] C x y)
  regroup C = isoToEquiv (iso (λ { ((x , y) , z) → x , y , z })
                               (λ { (x , y , z) → (x , y) , z }) (λ _ → refl) (λ _ → refl))

module At {w c r : Level} (T : RP.Signature w c r) where
  module C = HandlerFrontier.Checkpoints T
  module P = RP.Protocol T
  open P using (World; Program; Play; ret; call; bind)
  open C using (Trace; after; readAt; Obs)

  -- Enter the new resident as soon as the capture has been made. It
  -- may finish even when the original unfinished program has no run.
  edit : ∀ {a b x} {A : World → Type a} {B : World → Type b}
    (n : ℕ) (p : Program A x) →
    ((s : Trace n p) → Program B (fst (after n p s))) → Program B x
  edit zero p k = k tt*
  edit (suc n) (ret v) k = k tt*
  edit (suc n) (call o f) k = call o (λ v → edit n (f v) (λ s → k (v , s)))

  -- Installing the unedited waiting context at any cut reproduces the
  -- original bind, including every target command before and after it.
  unchanged : ∀ {a b x} {A : World → Type a} {B : World → Type b}
    (n : ℕ) (p : Program A x) (k : (y : World) → A y → Program B y) →
    edit n p (λ s → bind (snd (after n p s)) k) ≡ bind p k
  unchanged zero p k = refl
  unchanged (suc n) (ret v) k = refl
  unchanged (suc n) (call o f) k i = call o (λ v → unchanged n (f v) k i)

  -- Observations include the full run of the replacement resident and
  -- its dependent result. Only the reached prefixes enter this sum.
  edit-runs : ∀ {a b x q} {A : World → Type a} {B : World → Type b}
    (n : ℕ) (p : Program A x) (k : (s : Trace n p) → Program B (fst (after n p s)))
    (Q : Σ World B → Type q) →
    Obs (edit n p k) Q ≃ (Σ[ s ∈ Trace n p ] Obs (k s) Q)
  edit-runs zero p k Q = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
  edit-runs (suc n) (ret v) k Q = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
  edit-runs (suc n) (call o f) k Q =
    regroup (λ v u → Q (readAt (edit n (f v) (λ s → k (v , s))) u))
    ∙ₑ Σ-cong-equiv-snd (λ v → edit-runs n (f v) (λ s → k (v , s)) Q)
    ∙ₑ invEquiv (regroup (λ v s → Obs (k (v , s)) Q))

  module Seen {e} (Capability : World → Type e) where
    Frame = Σ World Capability

    -- A narrow interface can expose a label. A live editor can expose
    -- the remaining Program itself, so subsequent residents can execute
    -- or replace it. Both are typed at the actual target cut.
    record Instrument {a} (A : World → Type a) : Type (ℓ-max w (ℓ-max c (ℓ-max r (ℓ-max e a)))) where
      field
        {start} : World
        body : Program A start
        depth : ℕ
        expose : (s : Trace depth body) → Capability (fst (after depth body s))

      Histories = Trace depth body
      frame : Histories → Frame
      frame s = fst (after depth body s) , expose s
      Origins = fiber frame

      intervene : ∀ {b} {B : World → Type b} →
        ((y : World) → Capability y → Program B y) → Program B start
      intervene k = edit depth body (λ s → k (fst (frame s)) (snd (frame s)))

      -- The handoff test has no access to hidden coordinates of the
      -- prefix; all its further effects may depend on the exposed frame.
      meaning : ∀ {b q} {B : World → Type b} (k : (y : World) → Capability y → Program B y)
        (Q : Σ World B → Type q) → Obs (intervene k) Q ≃
        (Σ[ t ∈ Frame ] (Origins t × Obs (k (fst t) (snd t)) Q))
      meaning k Q = edit-runs depth body (λ s → k (fst (frame s)) (snd (frame s))) Q
                    ∙ₑ HandlerFrontier.partitionBy frame (λ t → Obs (k (fst t) (snd t)) Q)

      -- This machine returns whatever capability was visible at the
      -- given cut. Its final evidence can ask for the path to t.
      probe : (t : Frame) → Obs (intervene (λ y → ret)) (λ x → x ≡ t) ≃ Origins t
      probe t = edit-runs depth body (λ s → ret (expose s)) (λ x → x ≡ t)
                ∙ₑ Σ-cong-equiv-snd (λ s → isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl)))

    module Compare {a b} {A : World → Type a} {B : World → Type b}
                   (left : Instrument A) (right : Instrument B) where
      module L = Instrument left
      module R = Instrument right

      Same = (f : Frame) → L.Origins f ≃ R.Origins f

      sound : Same → ∀ {v q} {V : World → Type v}
        (k : (y : World) → Capability y → Program V y) (Q : Σ World V → Type q) →
        Obs (L.intervene k) Q ≃ Obs (R.intervene k) Q
      sound same k Q = L.meaning k Q ∙ₑ
        Σ-cong-equiv-snd (λ t → Σ-cong-equiv-fst {B = λ _ → Obs (k (fst t) (snd t)) Q} (same t))
        ∙ₑ invEquiv (R.meaning k Q)

      complete : ((k : (y : World) → Capability y → Program Capability y)
                  (Q : Frame → Type (ℓ-max w e)) → Obs (L.intervene k) Q ≃ Obs (R.intervene k) Q)
               → Same
      complete clients t = invEquiv (L.probe t) ∙ₑ clients (λ _ → ret) (λ x → x ≡ t) ∙ₑ R.probe t

-- Two handlers with no completed handoff can be equivalent to every
-- client at that boundary. A live image can intervene after the first
-- foreign answer, save the image, and return independently of the stuck
-- second question. This observation can never arise from a completed run.
module BeforeBlock where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Empty.Base as E using (⊥)
  open import Cubical.Data.Bool.Base using (Bool; false; true)

  T : RP.Signature ℓ-zero ℓ-zero ℓ-zero
  RP.Signature.World T = Unit
  RP.Signature.Command T _ = Bool
  RP.Signature.Answer T _ false = Unit
  RP.Signature.Answer T _ true = ⊥
  RP.Signature.next T _ _ _ = tt
  module C = At T
  module P = RP.Protocol T
  A : Unit → Type₀
  A _ = Unit

  blocked reported : P.Program A tt
  blocked = P.call true E.rec
  reported = P.call false (λ _ → blocked)

  module Closed = C.C.Boundary.Replace A blocked reported
  closed-same : Closed.Same
  closed-same t = isoToEquiv (iso (λ u → E.rec (fst (fst u))) (λ u → E.rec (fst (snd (fst u))))
                                  (λ u → E.rec (fst (snd (fst u)))) (λ u → E.rec (fst (fst u))))

  module View = C.Seen A
  one : P.Program A tt → View.Instrument A
  View.Instrument.start (one p) = tt
  View.Instrument.body (one p) = p
  View.Instrument.depth (one p) = 1
  View.Instrument.expose (one p) _ = tt
  module Active = View.Compare (one blocked) (one reported)

  -- The two expose the same token whenever they reach this cut.
  interrupted-differs : Active.Same → ⊥
  interrupted-differs same = fst (fst (fst (invEquiv (same (tt , tt))) ((tt , tt*) , refl)))
