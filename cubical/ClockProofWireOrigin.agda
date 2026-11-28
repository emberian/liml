{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofWireOrigin where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base as Empty using ()
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import OpenImageWire using (Words)
import ClockProofWire as W
import ClockProofWireMachine as M
import ClockProofWireRegraft as Gates
import ReflectedClockProofProgram as T
import ReflectedClockCoalescence as R

private
  Pair = M.Operand × M.Operand

  compare : Pair → M.Packet
  compare args = M.call (true , args)

  unpack : M.Packet → Maybe Pair
  unpack (M.call (true , args)) = just args
  unpack _ = nothing

  comparison? : Words → Bool
  comparison? (2 ∷ _) = true
  comparison? _ = false

  coordinates : Words → ℤ × ℤ
  coordinates (2 ∷ x ∷ y ∷ _) = W.unzig x , W.unzig y
  coordinates _ = W.unzig 0 , W.unzig 0

-- An untrusted word stream is run before the vat sees either decoded
-- operand. A five-word comparison receipt recovers its unique source
-- program pair and winding inputs, including their exact wire syntax.
module Comparison (w : Words) (l r full part : ℕ)
  (returned : M.machine w ≡ 2 ∷ l ∷ r ∷ full ∷ part ∷ []) where
  row = 2 ∷ l ∷ r ∷ full ∷ part ∷ []

  private
    Found = Σ[ args ∈ Pair ] (M.decode w ≡ just (compare args))

    find : (v : Maybe M.Packet) → M.decode w ≡ v → Found
    find nothing h = Empty.rec (false≢true (cong comparison? (sym (M.refuses w h) ∙ returned)))
    find (just M.hello) h = Empty.rec (false≢true (cong comparison? (sym (snd (M.received w h)) ∙ returned)))
    find (just (M.call (false , f , m))) h =
      Empty.rec (false≢true (cong comparison? (sym (snd (M.received w h)) ∙ returned)))
    find (just (M.call (true , args))) h = args , h

    found = find (M.decode w) refl

  operands = fst found
  left = fst operands
  right = snd operands
  f = fst left
  g = fst right
  m = snd left
  n = snd right

  source : M.encode (compare operands) ≡ w
  source = M.encode-decode w (snd found)

  unique : (other : Pair) → M.encode (compare other) ≡ w → other ≡ operands
  unique other e = just-inj _ _ (cong unpack (just-inj _ _
    (sym (M.decode-encode (compare other)) ∙ cong M.decode e ∙ snd found)))

  exact : M.compare-response (M.output f m) (M.output g n) ≡ row
  exact = sym (snd (M.received w (snd found))) ∙ returned

  outputs : (W.unzig l , W.unzig r) ≡ (M.output f m , M.output g n)
  outputs = sym (cong coordinates exact) ∙ cong₂ _,_ (W.unzig-zig (M.output f m)) (W.unzig-zig (M.output g n))

  -- A peer may supply any source receipts at the decoded coordinates.
  -- Accepting the wire says nothing about authenticity of the peer.
  -- The two equalities below are the paid boundary at the actual vat.
  module At (a b : T.Offered) (same-left : m ≡ T.original a) (same-right : n ≡ T.original b) where
    private
      parsed : M.decode w ≡ just (M.compare-packet f (T.original a) g (T.original b))
      parsed = snd found ∙ cong₂ (λ x y → just (M.compare-packet f x g y)) same-left same-right

    module H = Gates.Received f g a b w parsed

    full-repair : full ≡ 1 → R.Merge.Regrafts H.H.s H.H.t
    full-repair hit = H.regraft (cong Gates.whole returned ∙ cong just hit)

    impossible : full ≡ 0 → R.Merge.Regrafts H.H.s H.H.t → Empty.⊥
    impossible hit = H.Full.reject (cong Gates.whole returned ∙ cong just hit)

    project : part ≡ 1 → R.projected H.H.s ≡ R.projected H.H.t
    project hit = H.project (cong Gates.projected returned ∙ cong just hit)

    separated : part ≡ 0 → R.projected H.H.s ≡ R.projected H.H.t → Empty.⊥
    separated hit = H.Projected.reject (cong Gates.projected returned ∙ cong just hit)
