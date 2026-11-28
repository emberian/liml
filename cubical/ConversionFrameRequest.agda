{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameRequest where

open import Cubical.Foundations.Prelude hiding (Sub; empty; Lift)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Transport using (substComposite; transport⁻-fillerExt)
open import Cubical.Foundations.GroupoidLaws using (symDistr)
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
    during = Frame.total

    resumed : {a b : Point} (t : Trip a b) → send a ≡ send b
    resumed t = cong send (during t)

    request-clock : {a b : Point} (t : Trip a b) →
                    cong (R.request-key x) (resumed t) ≡ fst t
    request-clock t = refl

    -- A reopened frame already contains an executable packet. Retarget that
    -- packet using the supplied clock. An independently received answer
    -- travels back to the lexical environment of the suspended callback.
    module Retarget (a : Point) {z : X} (p : here a ≡ z) where
      replies-back : PathP (λ i → F (p i) → reply a) (λ v → v) (subst F (sym p))
      replies-back = transport⁻-fillerExt (cong F p)

      moved-packet : R.Payload x A z
      moved-packet = subst (λ q → F (gate x q)) p (warrant a) ,
        (λ v → destination a (subst F (sym p) v)) , (λ v → callback a (subst F (sym p) v))

      packet-line : PathP (λ i → R.Payload x A (p i)) (packet a) moved-packet
      packet-line i = subst-filler (λ q → F (gate x q)) p (warrant a) i ,
        (λ v → destination a (replies-back i v)) , (λ v → callback a (replies-back i v))

      arrived : Point
      arrived = z , moved-packet , transport (λ i → Audit (p i) (packet-line i)) (stamp a)

      trip : Trip a arrived
      trip = p , (λ i → packet-line i , transport-filler (λ j → Audit (p j) (packet-line j)) (stamp a) i)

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

    module Return {u} (Policy : (z : Point) (v : reply z) → P.Play (callback z v) → Type u) where
      Report : Point → Type (ℓ-max ℓ u)
      Report z = Σ[ v ∈ reply z ] Σ[ run ∈ P.Play (callback z v) ] Policy z v run

      -- Pull an independent destination reply, its selected play, and the
      -- proof concerning that very play back to the source environment.
      module _ {a b : Point} (t : Trip a b) where
        returning : (r : Report b) → Report a
        returning (v , h) = Rv.received , transport
          (λ i → Check.Runs (during t (~ i)) (Rv.reply-line (~ i))) h
          where
          module Rv = ReplyAt t v
          module Check = Rv.Evidence Policy

        returning-line : (r : Report b) →
                         PathP (λ i → Report (during t i)) (returning r) r
        returning-line (v , h) i = Rv.reply-line i , transport-filler
          (λ j → Check.Runs (during t (~ j)) (Rv.reply-line (~ j))) h (~ i)
          where
          module Rv = ReplyAt t v
          module Check = Rv.Evidence Policy

        return-as-subst : (r : Report b) → subst Report (sym (during t)) r ≡ returning r
        return-as-subst r = fromPathP (symP (returning-line r))

      compose : {a b c : Point} (s : Trip a b) (t : Trip b c) (r : Report c) →
                returning (Frame.join s t) r ≡ returning s (returning t r)
      compose s t r = sym (return-as-subst (Frame.join s t) r)
        ∙ cong (λ p → subst Report (sym p) r) (Frame.total-join s t)
        ∙ cong (λ p → subst Report p r) (symDistr (during s) (during t))
        ∙ substComposite Report (sym (during t)) (sym (during s)) r
        ∙ cong (subst Report (sym (during s))) (return-as-subst t r)
        ∙ return-as-subst s (returning t r)

      -- A square can move *both* endpoints. A compatible remote report
      -- yields a square of returns even when the reports contain higher data.
      square : {a a′ b b′ : Point} (l : a ≡ a′) (r : b ≡ b′)
               {s : Trip a b} {t : Trip a′ b′} →
               PathP (λ j → Trip (l j) (r j)) s t →
               {v : Report b} {v′ : Report b′} → PathP (λ j → Report (r j)) v v′ →
               PathP (λ j → Report (l j)) (returning s v) (returning t v′)
      square l r h v j = returning (h j) (v j)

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

        module Refold (w : Evidence d) where
          module Once = R.Key d kz (pathThen bridge next)
          route = p g ∙ q g
          staged = Frame.join (leg w) (second-leg (carry w))
          straight : singlP (λ i → C.Decorated (route i)) (snd (save d w))
          straight = (R.packet Once.changed g , transport (λ i → Audit (route i) (Once.packet-line g i)) w) ,
            λ i → Once.packet-line g i , transport-filler (λ j → Audit (route j) (Once.packet-line g j)) w i

          -- Endpoints may have different source term representatives. The
          -- cubical square matches the twice-rekeyed command and certificate
          -- to the one term authored with pathThen, over precisely p∙q.
          coherent : (snd (save N.changed (carry-again (carry w))) , snd staged) ≡ straight
          coherent = isPropSinglP _ _

          execution : PathP (λ j → C.send (save d w) ≡ C.send (z g , fst (coherent j)))
                            (C.resumed staged) (Once.program-path g)
          execution j i = C.send (route i , snd (coherent j) i)

    module Square (d : Req) {y : G → X} (ky : Tm G (λ _ → X) y)
                  {p q : (g : G) → D.nameOf d g ≡ y g}
                  (b : Tm G (λ h → D.nameOf d h ≡ y h) p)
                  (c : Tm G (λ h → D.nameOf d h ≡ y h) q)
                  (h : (g : G) → p g ≡ q g) (w : Evidence d) where
      module S = R.Square d ky b c h
      module One = Key d ky b
      module Other = Key d ky c

      -- The underlying square is the one chosen by the source theorem;
      -- only the additional audit face needs filling. Both endpoint
      -- certificates and their trails evolve in this square.
      audit-square : PathP
        (λ j → singlP (λ i → Audit (h g j i) (S.coherent g j .snd i)) w)
        (One.carry w , λ i → One.leg w .snd i .snd)
        (Other.carry w , λ i → Other.leg w .snd i .snd)
      audit-square = toPathP (isPropSinglP _ _)

      endpoint : save One.K.changed (One.carry w) ≡ save Other.K.changed (Other.carry w)
      endpoint j = y g , S.coherent g j .fst , audit-square j .fst

      natural : PathP (λ j → Frame.Trip (save d w) (endpoint j)) (One.leg w) (Other.leg w)
      natural j = h g j , λ i → S.coherent g j .snd i , audit-square j .snd i
