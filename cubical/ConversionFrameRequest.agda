{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameRequest where

open import Cubical.Foundations.Prelude hiding (Sub; empty; Lift)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ConversionFrame
import ResidentLanguage
import RequestConversion
import SourceEquations

module Requests {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  module R = RequestConversion.At X F gate
  module L = SourceEquations.Laws X F gate
  open M hiding (carry)

  -- Audit may depend on the warrant, reply-indexed destination, and entire
  -- body. A path between two such certificates is data in its own right.
  module At {e} (x : X) (A : X → Type ℓ)
            (Audit : (q : X) → R.Payload x A q → Type e) where
    Decorated : X → Type (ℓ-max ℓ e)
    Decorated q = Σ (R.Payload x A q) (Audit q)

    module Frame = ConversionFrame.Paths Decorated
    open Frame using (Point; Trip)

    here : Point → X
    here = fst

    packet : (a : Point) → R.Payload x A (here a)
    packet a = a .snd .fst

    warrant : (a : Point) → F (gate x (here a))
    warrant a = packet a .fst

    stamp : (a : Point) → Audit (here a) (packet a)
    stamp a = a .snd .snd

    reply : Point → Type ℓ
    reply a = F (here a)

    destination : (a : Point) → reply a → X
    destination a = packet a .snd .fst

    callback : (a : Point) (v : reply a) → P.Program A (destination a v)
    callback a = packet a .snd .snd

    send : Point → P.Program A x
    send a = R.enact {q = here a} (packet a)

    during : {a b : Point} → Trip a b → a ≡ b
    during (p , l) i = p i , l i

    resumed : {a b : Point} (t : Trip a b) → send a ≡ send b
    resumed t = cong send (during t)

    request-clock : {a b : Point} (t : Trip a b) →
                    cong (R.request-key x) (resumed t) ≡ fst t
    request-clock t = refl

    -- An actual reply arrives at the *far* end. The waiting callback is
    -- recovered by following the very same line backwards. Its receipt
    -- has a type that depends on both the reply and the selected program.
    module ReplyAt {a b : Point} (t : Trip a b) (v : reply b) where
      received : reply a
      received = subst F (sym (fst t)) v

      reply-line : PathP (λ i → reply (during t i)) received v
      reply-line i = subst-filler F (sym (fst t)) v (~ i)

      next-line : destination a received ≡ destination b v
      next-line i = destination (during t i) (reply-line i)

      branch-line : PathP (λ i → P.Program A (next-line i)) (callback a received) (callback b v)
      branch-line i = callback (during t i) (reply-line i)

      module Evidence {s} (Policy : (z : Point) (answer : reply z) →
                                P.Play (callback z answer) → Type s) where
        Runs : (z : Point) (answer : reply z) → Type (ℓ-max ℓ s)
        Runs z answer = Σ (P.Play (callback z answer)) (Policy z answer)

        recheck : Runs a received ≃ Runs b v
        recheck = pathToEquiv (λ i → Runs (during t i) (reply-line i))

        carried : (u : Runs a received) →
                  PathP (λ i → Runs (during t i) (reply-line i)) u (fst recheck u)
        carried = transport-filler (λ i → Runs (during t i) (reply-line i))

        after-run : Runs a received → Σ X A
        after-run u = P.end (callback b v) (fst (fst recheck u)) ,
                      P.value (callback b v) (fst (fst recheck u))

        stop-value : (u : Runs a received) →
          (P.end (callback a received) (fst u) , P.value (callback a received) (fst u))
          ≡ after-run u
        stop-value u i = P.end (branch-line i) (fst (carried u i)) ,
                         P.value (branch-line i) (fst (carried u i))

  module Source {e} {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ}
                (g : G) (Audit : (q : X) → R.Payload (x g) A q → Type e) where
    module C = At (x g) A Audit
    module Frame = C.Frame
    Req = L.Request {Γ = Γ} {x = x} {A = A}
    module D = L.Request

    Evidence : Req → Type e
    Evidence d = Audit (D.nameOf d g) (R.packet d g)

    save : (d : Req) → Evidence d → Frame.Point
    save d w = D.nameOf d g , R.packet d g , w

    -- The original source equivalence classifies command paths by FOUR
    -- dependent pieces. Reattach the proof along these exact pieces.
    Assembled : (d d′ : Req) → Evidence d → Evidence d′ → Type _
    Assembled d d′ u v =
      Σ[ t ∈ L.Pieces d d′ g ]
        PathP (λ i → Audit (t .fst i)
                     (t .snd .fst i , t .snd .snd .fst i , t .snd .snd .snd i)) u v

    components : (d d′ : Req) (u : Evidence d) (v : Evidence d′) →
                 Frame.Trip (save d u) (save d′ v) ≃ Assembled d d′ u v
    components d d′ u v = isoToEquiv (iso unpack pack (λ _ → refl) (λ _ → refl))
      where
      unpack : Frame.Trip (save d u) (save d′ v) → Assembled d d′ u v
      unpack (p , l) = (p , (λ i → fst (fst (l i))) ,
                              (λ i → fst (snd (fst (l i)))) ,
                              (λ i → snd (snd (fst (l i))))) , λ i → snd (l i)
      pack : Assembled d d′ u v → Frame.Trip (save d u) (save d′ v)
      pack ((p , w , r , k) , s) = p , λ i → (w i , r i , k i) , s i

    module Key (d : Req) {y : G → X} (ky : Tm G (λ _ → X) y)
               {p : (h : G) → D.nameOf d h ≡ y h}
               (bridge : Tm G (λ h → D.nameOf d h ≡ y h) p) where
      module K = R.Key d ky bridge

      carry : Evidence d → Evidence K.changed
      carry = transport (λ i → Audit (p g i) (K.packet-line g i))

      leg : (w : Evidence d) → Frame.Trip (save d w) (save K.changed (carry w))
      leg w = p g , λ i → K.packet-line g i ,
                           transport-filler (λ j → Audit (p g j) (K.packet-line g j)) w i

      faithful : (w : Evidence d) → C.resumed (leg w) ≡ K.program-path g
      faithful w = refl

      module Then {z : G → X} (kz : Tm G (λ _ → X) z) {q : (h : G) → y h ≡ z h}
                  (next : Tm G (λ h → y h ≡ z h) q) where
        module N = R.Key K.changed kz next

        carry-again : Evidence K.changed → Evidence N.changed
        carry-again = transport (λ i → Audit (q g i) (N.packet-line g i))

        second-leg : (u : Evidence K.changed) →
                     Frame.Trip (save K.changed u) (save N.changed (carry-again u))
        second-leg u = q g , λ i → N.packet-line g i ,
                         transport-filler (λ j → Audit (q g j) (N.packet-line g j)) u i

        -- One captured source key conversion is already complete. The
        -- other is still available to the resident at this specific cut.
        parked : (w : Evidence d) →
                 Frame.Paused (save K.changed (carry w))
                              (Frame.join (leg w) (second-leg (carry w)))
        parked w = leg w , second-leg (carry w) , refl
