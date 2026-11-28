{-# OPTIONS --cubical --safe --guardedness #-}
module PortableHistory where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; retEq; fiber)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv)
import ResidentProtocol as RP
import HandlerFrontier as HF
import ConversionFrame

-- A cut can lie inside any nested ordinary or method continuation. A
-- program may already have returned before the requested event budget.
module Model {w c r a} (S : RP.Signature w c r) (A : RP.Signature.World S → Type a) where
  private module P = RP.Protocol S
  private module H = HF.Checkpoints S using (Trace; after; module Pending)
  private module Stop = H.Pending (λ (x : P.World) (v : A x) → P.ret {A = A} v)
                  using (inspect; completions)
  module Frame = ConversionFrame.Paths (P.Program A) using (Point; Trip; total; join)

  module Open {x} (p : P.Program A x) (n : ℕ) where
    Trace = H.Trace n p
    residual : Trace → Frame.Point
    residual = H.after n p

    private
      finish : ∀ {y} (q : P.Program A y) → P.bind q (λ _ → P.ret) ≡ q
      finish = P.bind-unit
      add-stop = pathToEquiv (cong P.Play (sym (finish p)))

    history : P.Play p → Trace
    history h = Stop.inspect n p (fst add-stop h)

    -- The saved prefix includes the concrete reply and every permit
    -- already used. A completion includes the path of agreement with it.
    completions : (t : Trace) → fiber history t ≃ P.Play (snd (residual t))
    completions t = Σ-cong-equiv-fst {B = λ h → Stop.inspect n p h ≡ t} add-stop
      ∙ₑ Stop.completions n p t ∙ₑ pathToEquiv (cong P.Play (finish (snd (residual t))))

    module Park (t : Trace) where
      record Image : Type (ℓ-max w (ℓ-max c (ℓ-max r a))) where
        constructor at
        field
          current : Frame.Point
          route : Frame.Trip (residual t) current
      open Image public

      move : ∀ {y} → fst (residual t) ≡ y → Image
      move {y} clock = at (y , P.move clock (snd (residual t)))
        (clock , transport-filler (λ i → P.Program A (clock i)) (snd (residual t)))

      forward : (img : Image) {z : Frame.Point} → Frame.Trip (current img) z → Image
      forward (at _ past) future = at _ (Frame.join past future)

      play : (img : Image) → fiber history t ≃ P.Play (snd (current img))
      play img = completions t ∙ₑ pathToEquiv (λ i → P.Play (snd (Frame.total (route img) i)))

      proof : ∀ {v} (img : Image) (Q : fiber history t → Type v) → Σ (fiber history t) Q ≃
        (Σ[ h ∈ P.Play (snd (current img)) ] Q (invEq (play img) h))
      proof img Q = Σ-cong-equiv (play img) (λ u → pathToEquiv (cong Q (sym (retEq (play img) u))))
