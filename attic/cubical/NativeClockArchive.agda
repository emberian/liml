{-# OPTIONS --cubical --safe --guardedness #-}
module NativeClockArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedClock as R
import TicketCompilation as N
import TwoPort as P

Key = R.R.Key R.R.empty
board : Key → P.TwoPort
board q = R.M.val-key q tt*

-- Read the *emitted* warrant and the result of the actual typed run
-- caught in the higher archive. Both are sections of the moving board.
issued returned : (q : Key) → R.Archive q → P.Address (board q)
issued q (γ , ρ) = lower (R.Request.read-warrant q (R.Request.run q γ))
returned q (γ , ρ) = lower (R.M.P.value (R.Request.run q γ) ρ)

coordinates : (q : Key) → R.Archive q → P.Address (board q) × P.Address (board q)
coordinates q a = issued q a , returned q a

coordinates-carry : ∀ {q r} (p : q ≡ r) (a : R.Archive q) →
  coordinates r (subst R.Archive p a) ≡
    (subst P.Address (cong board p) (issued q a) , subst P.Address (cong board p) (returned q a))
coordinates-carry p a i =
  sym (substCommSlice R.Archive (λ q → P.Address (board q)) issued p a) i ,
  sym (substCommSlice R.Archive (λ q → P.Address (board q)) returned p a) i

-- Payloads can differ arbitrarily. This positive representation concerns
-- both tagged coordinates of a carried archive, rather than the request
-- convention of pushing authority and pulling a remote answer backward.
native : ℕ → ℕ → R.Archive R.clock → ℕ × ℕ
native n m a = N.pack n (issued R.clock a) , N.pack m (returned R.clock a)

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module T = N.At X F gate
  module In {G : Type ℓ} (Γ : T.C.P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    module C = T.In Γ x A
    module W = C.W

    represented : ∀ {a b} (w : W.Word a b) (axis : Bool) (p : R.clock {R.R.empty} ≡ R.clock)
      → cong board p ≡ C.clock w axis → (z : R.Archive R.clock) (n m : ℕ) →
      native n m (subst R.Archive p z) ≡
        (N.pack n (W.wire-port (R.sent z) (W.trace w axis)) ,
         N.pack m (W.wire-port (R.answered z) (W.trace w axis)))
    represented w axis p agrees z n m =
      cong (λ (t : Bool × Bool) → N.pack n (fst t) , N.pack m (snd t))
        (coordinates-carry p z ∙
         (λ i → subst P.Address (agrees i) (R.sent z) , subst P.Address (agrees i) (R.answered z)) ∙
         (λ i → C.action w axis (R.sent z) i , C.action w axis (R.answered z) i))

    -- A single concrete right-arm rewrite represents the reflected
    -- named turn on the second port, including its path into the clock.
    module Right {g b b′} (c : C.S.Guard g) (l : C.S.Raw) (s : C.S.Step b b′) where
      edge = C.S.right c l s
      word = W.forth edge W.done

      matches : cong board (R.turn {R.R.empty}) ≡ C.clock word true
      matches = cong (cong (C.board true)) (rUnit (C.S.edge edge))

      archive-run : (z : R.Archive R.clock) (n m : ℕ) →
        native n m (subst R.Archive R.turn z) ≡
        (N.pack n (W.wire-port (R.sent z) (W.trace word true)) ,
         N.pack m (W.wire-port (R.answered z) (W.trace word true)))
      archive-run = represented word true R.turn matches

-- A received reflected archive has the published port at false and the
-- answered port at true. Its named conversion moves each actual ticket,
-- including when their high payloads disagree.
sample-return : native 50 63 (subst R.Archive R.turn R.sample) ≡ (101 , 126)
sample-return i = N.pack 50 (R.carried-sent i) , N.pack 63 (R.carried-answered i)
