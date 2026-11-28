{-# OPTIONS --cubical --safe --guardedness #-}
module NativeClockMonodromy where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Foundations.Univalence using (ua; uaβ; ~uaβ)
open import Cubical.Foundations.Transport using (substComposite; substCommSlice; subst⁻Subst)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length; map)
import TwoPort as Port
import TicketCompilation as Wire
import RekeyHolonomy as H
import CriticalClock

-- An enriched ticket has exactly the native payload and low port bit,
-- together with a reply at a second, varying type. A room can inspect it.
data Phase : Type where inlet dwell outlet : Phase

next previous : Phase → Phase
next inlet = dwell
next dwell = outlet
next outlet = inlet
previous inlet = outlet
previous dwell = inlet
previous outlet = dwell

rotation : Phase ≃ Phase
rotation = isoToEquiv (iso next previous (λ { inlet → refl ; dwell → refl ; outlet → refl })
  (λ { inlet → refl ; dwell → refl ; outlet → refl }))

Base = Phase × (Port.TwoPort × Type₀)
board : Base → Port.TwoPort
board z = fst (snd z)
hidden : Base → Type₀
hidden z = snd (snd z)

Ticket : Base → Type₁
Ticket z = Wire.Ticket (board z) × Lift {j = ℓ-suc ℓ-zero} (hidden z)
module Enriched = H.Replay Base Ticket
module Router = H.Routing Base Ticket

-- This square holds for every path of worlds and arbitrary warrant and
-- reply. Consequently sending and pulling back a reply have exactly the
-- native ticket behavior after forgetting the extra coordinate.
issue-erases : ∀ {x y} (p : x ≡ y) (u : Ticket x) →
  fst (Enriched.issued x y p u) ≡ Wire.Resident.issued (board x) (board y) (cong board p) (fst u)
issue-erases p u = sym (substCommSlice Ticket (λ z → Wire.Ticket (board z)) (λ _ → fst) p u)

reply-erases : ∀ {x y} (p : x ≡ y) (u : Ticket x) (v : Ticket y) →
  fst (Enriched.replay x y p u v) ≡
  Wire.Resident.replay (board x) (board y) (cong board p) (fst u) (fst v)
reply-erases p u v = sym (substCommSlice Ticket (λ z → Wire.Ticket (board z)) (λ _ → fst) (sym p) v)

hidden-reply : ∀ {x y} (p : x ≡ y) (u : Ticket x) (v : Ticket y) →
  lower (snd (Enriched.replay x y p u v)) ≡ subst hidden (sym p) (lower (snd v))
hidden-reply p u v = sym (substCommSlice Ticket hidden (λ _ t → lower (snd t)) (sym p) v)

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module Native = Wire.At X F gate
  module In {G : Type ℓ} (Γ : Native.C.P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    module N = Native.In Γ x A
    module S = N.S
    module W = N.W

    -- An algebra on the actual higher presentation. Independent left and
    -- right conversions fill the required square because this family only
    -- acts in the right direction. Its right action can have any order.
    module Action (V : Type₀) (g : V ≃ V) where
      change : ∀ {a b} → S.Step a b → V ≡ V
      change (S.β-true _ _) = refl
      change (S.β-false _ _) = refl
      change (S.left _ _ _) = refl
      change (S.right _ _ _) = ua g

      family : S.Form → Type₀
      family (S.node _) = V
      family (S.edge s i) = change s i
      family (S.independent c l r i j) = ua g j

      fwd rev : ∀ {a b} → S.Step a b → V → V
      fwd (S.β-true _ _) v = v
      fwd (S.β-false _ _) v = v
      fwd (S.left _ _ _) v = v
      fwd (S.right _ _ _) v = fst g v
      rev (S.β-true _ _) v = v
      rev (S.β-false _ _) v = v
      rev (S.left _ _ _) v = v
      rev (S.right _ _ _) v = invEq g v

      forward : ∀ {a b} (s : S.Step a b) v → transport (change s) v ≡ fwd s v
      forward (S.β-true _ _) v = transportRefl v
      forward (S.β-false _ _) v = transportRefl v
      forward (S.left _ _ _) v = transportRefl v
      forward (S.right _ _ _) v = uaβ g v

      backward : ∀ {a b} (s : S.Step a b) v → transport (sym (change s)) v ≡ rev s v
      backward (S.β-true _ _) v = transportRefl v
      backward (S.β-false _ _) v = transportRefl v
      backward (S.left _ _ _) v = transportRefl v
      backward (S.right _ _ _) v = ~uaβ g v

      act : ∀ {a b} → W.Word a b → V → V
      act W.done v = v
      act (W.forth s w) v = act w (fwd s v)
      act (W.back s w) v = act w (rev s v)

      correct : ∀ {a b} (w : W.Word a b) v → subst family (W.route w) v ≡ act w v
      correct {a = a} W.done v = substRefl {B = family} {x = S.node a} v
      correct (W.forth s w) v = substComposite family (S.edge s) (W.route w) v
        ∙ cong (subst family (W.route w)) (forward s v) ∙ correct w (fwd s v)
      correct (W.back s w) v = substComposite family (sym (S.edge s)) (W.route w) v
        ∙ cong (subst family (W.route w)) (backward s v) ∙ correct w (rev s v)

      pull : ∀ {a b} → W.Word a b → V → V
      pull W.done v = v
      pull (W.forth s w) v = rev s (pull w v)
      pull (W.back s w) v = fwd s (pull w v)

      fwd-rev : ∀ {a b} (s : S.Step a b) v → fwd s (rev s v) ≡ v
      fwd-rev (S.β-true _ _) v = refl
      fwd-rev (S.β-false _ _) v = refl
      fwd-rev (S.left _ _ _) v = refl
      fwd-rev (S.right _ _ _) v = secEq g v

      rev-fwd : ∀ {a b} (s : S.Step a b) v → rev s (fwd s v) ≡ v
      rev-fwd (S.β-true _ _) v = refl
      rev-fwd (S.β-false _ _) v = refl
      rev-fwd (S.left _ _ _) v = refl
      rev-fwd (S.right _ _ _) v = retEq g v

      undo : ∀ {a b} (w : W.Word a b) v → act w (pull w v) ≡ v
      undo W.done v = refl
      undo (W.forth s w) v = cong (act w) (fwd-rev s (pull w v)) ∙ undo w v
      undo (W.back s w) v = cong (act w) (rev-fwd s (pull w v)) ∙ undo w v

      pull-correct : ∀ {a b} (w : W.Word a b) v → subst family (sym (W.route w)) v ≡ pull w v
      pull-correct w v = cong (subst family (sym (W.route w)))
        (sym (correct w (pull w v) ∙ undo w v)) ∙ subst⁻Subst family (W.route w) (pull w v)

      -- The worker observes the left axis, even when it logs *all* steps.
      map-world : S.Form → Base
      map-world z = inlet , N.board false z , family z

      root : Base
      root = inlet , Port.standard , V

      path : ∀ {a b} → W.Word a b → root ≡ root
      path w = cong map-world (W.route w)

      public-action : ∀ {a b} (w : W.Word a b) (n m : ℕ) (k b₀ : Bool) (s t : V) →
        let u = lift (n , k) , lift s
            v = lift (m , b₀) , lift t in
        Path (ℕ × ℕ)
          (Wire.encode (fst (Enriched.issued root root (path w) u)) ,
           Wire.encode (fst (Enriched.replay root root (path w) u v)))
          (Wire.pack n (W.wire-port k (W.trace w false)) ,
           Wire.pack m (W.wire-port b₀ (W.trace w false)))
      public-action w n m k b₀ s t =
        (λ i → Wire.encode (issue-erases (path w) (lift (n , k) , lift s) i) ,
                Wire.encode (reply-erases (path w) (lift (n , k) , lift s) (lift (m , b₀) , lift t) i))
        ∙ N.wire-request w false n m k b₀


    module Hidden = Action Phase rotation

    -- Every fixed native idle/swap word acts involutively on the *whole*
    -- ticket, since its payload never changes. No alternative assignment
    -- of (payload,port) codes can make that action realize a three-cycle.
    native-move : List Bool → ℕ × Bool → ℕ × Bool
    native-move log (n , b) = n , W.wire-port b log

    no-recoding : (log : List Bool) (encode : Phase → ℕ × Bool) →
      (∀ x y → encode x ≡ encode y → x ≡ y) →
      ((x : Phase) → encode (next x) ≡ native-move log (encode x)) → ⊥
    no-recoding log encode inj action = subst separate clash tt
      where
      twice : (t : ℕ × Bool) → native-move log (native-move log t) ≡ t
      twice (n , b) i = n , N.invol log b i
      clash : outlet ≡ inlet
      clash = inj outlet inlet (action dwell ∙ cong (native-move log) (action inlet) ∙ twice (encode inlet))
      separate : Phase → Type
      separate outlet = Unit
      separate dwell = ⊥
      separate inlet = ⊥

    module AtLeaf (leaf : S.Raw) where
      module Critical = CriticalClock.At.AtLeaf X F gate Γ x A leaf
      open Native.C.P.M using (trueT)
      open Critical using (dead; mid)

      direct = S.β-true leaf dead
      inner = S.right trueT leaf (S.β-false leaf leaf)
      outer = S.β-true leaf leaf

      -- Same endpoints, opposite orientations of the original erased-arm
      -- critical overlap. The observed port sees three idle instructions.
      clockwise counterclockwise : W.Word leaf leaf
      clockwise = W.back direct (W.forth inner (W.forth outer W.done))
      counterclockwise = W.back outer (W.back inner (W.forth direct W.done))

      logged : W.trace clockwise false ≡ W.trace counterclockwise false
      logged = refl

      -- The installed source clause dispatches on the pulled answer. Its
      -- return value is the same true term at each possible landing room.
      turn = Hidden.root
      warrant answer : Ticket turn
      warrant = lift (50 , false) , lift inlet
      answer = lift (63 , true) , lift inlet

      dispatch : Ticket turn → Base
      dispatch t = lower (snd t) , Port.standard , Phase

      room : W.Word leaf leaf → Phase
      room w = fst (Router.landing turn turn (Hidden.path w) warrant dispatch answer)

      destination : ∀ w → room w ≡ Hidden.pull w inlet
      destination w = cong fst (Router.landing-β turn turn (Hidden.path w) warrant dispatch answer)
        ∙ hidden-reply (Hidden.path w) warrant answer ∙ Hidden.pull-correct w inlet

      clockwise-room : room clockwise ≡ outlet
      clockwise-room = destination clockwise

      counterclockwise-room : room counterclockwise ≡ dwell
      counterclockwise-room = destination counterclockwise

      outlet≢dwell : outlet ≡ dwell → ⊥
      outlet≢dwell p = subst test p (lift tt)
        where
        test : Phase → Type
        test inlet = ⊥
        test dwell = ⊥
        test outlet = Lift Unit

      different-landings : room clockwise ≡ room counterclockwise → ⊥
      different-landings p = outlet≢dwell (sym clockwise-room ∙ p ∙ counterclockwise-room)

      bit : Bool → ℕ
      bit false = 0
      bit true = 1

      -- Head is the low bit, with the leading sentinel of rq_clock_code.
      clock-code : List Bool → ℕ
      clock-code [] = 1
      clock-code (b ∷ rest) = Wire.pack (clock-code rest) b

      -- Opcode 22, closed key 13, origin port 0, empty prefix word.
      -- The two admitted facts validate the warrant and reply on the
      -- stationary port. The native continuation returns literal 1.
      request-packet : W.Word leaf leaf → List ℕ
      request-packet w =
        22 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ length log ∷ 100 ∷ 127 ∷ 0 ∷ 13 ∷ 100 ∷ 2 ∷ 13 ∷ 127 ∷
        (map bit log ++ (1 ∷ 13 ∷ 1 ∷ 13 ∷ 1 ∷ 1 ∷ 6 ∷ []))
        where log = W.trace w false

      return-fields : List Bool → ℕ × ℕ → List ℕ
      return-fields log (wt , rt) = 1 ∷ 13 ∷ 0 ∷ bit (W.wire-port false log) ∷ clock-code log
        ∷ 100 ∷ wt ∷ rt ∷ 127 ∷ 1 ∷ []

      -- Expose the enriched resident's *actual* transported ticket fields
      -- in the success layout of requestTicketMove.rq_move. An arbitrary
      -- route still requires native admission before claiming success.
      projected-return : W.Word leaf leaf → List ℕ
      projected-return w = return-fields (W.trace w false)
        (Wire.encode (fst (Enriched.issued turn turn (Hidden.path w) warrant)) ,
         Wire.encode (fst (Enriched.replay turn turn (Hidden.path w) warrant answer)))

      reply-words : List ℕ
      reply-words = 1 ∷ 13 ∷ 0 ∷ 0 ∷ 8 ∷ 100 ∷ 100 ∷ 127 ∷ 127 ∷ 1 ∷ []

      identical-requests : request-packet clockwise ≡ request-packet counterclockwise
      identical-requests = refl

      first-return : projected-return clockwise ≡ reply-words
      first-return = cong (return-fields (W.trace clockwise false))
        (Hidden.public-action clockwise 50 63 false true inlet inlet)

      second-return : projected-return counterclockwise ≡ reply-words
      second-return = cong (return-fields (W.trace counterclockwise false))
        (Hidden.public-action counterclockwise 50 63 false true inlet inlet)

      -- Even an inspector that sees the entire accepted request and return
      -- packet cannot recover the richer routed continuation.
      no-packet-dispatch : (decode : List ℕ → List ℕ → Phase) →
        ((w : W.Word leaf leaf) → decode (request-packet w) (projected-return w) ≡ room w) → ⊥
      no-packet-dispatch decode agrees = different-landings
        (sym (agrees clockwise) ∙ cong₂ decode identical-requests (first-return ∙ sym second-return)
          ∙ agrees counterclockwise)

-- The source of the critical reduction can be closed. No host callback
-- is needed to build its leaf, which returns the object-language true.
module Closed where
  module U = At Unit (λ _ → Unit) (λ _ _ → tt)
  module M = U.Native.C.P.M
  module Example = U.In M.empty (λ _ → tt) (λ _ → M.Flag)
  module Run = Example.AtLeaf (M.finish M.trueT)
  open Run public using (clockwise; counterclockwise; identical-requests; first-return; second-return;
                         different-landings; no-packet-dispatch)
