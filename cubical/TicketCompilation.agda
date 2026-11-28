{-# OPTIONS --cubical --safe --guardedness #-}
module TicketCompilation where

open import Cubical.Foundations.Prelude hiding (empty; Sub)
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Bool using (Bool; not; notnot; false; true)
open import Cubical.Data.Nat.Base using (ℕ; suc; doubleℕ)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma.Base using (_×_)
import ClockWords
import TwoPort as Board
import RekeyHolonomy

-- The native ticket is a payload plus a low port bit. Instantiate the
-- actual resident demand with this fiber, so its issued warrant and the
-- source reply received by its clause can be observed on the wire.
Ticket : Board.TwoPort → Type₁
Ticket port = Lift {j = ℓ-suc ℓ-zero} (ℕ × Board.Address port)

module Resident = RekeyHolonomy.Replay Board.TwoPort Ticket

pack : ℕ → Bool → ℕ
pack n false = doubleℕ n
pack n true = suc (doubleℕ n)

encode : Ticket Board.standard → ℕ
encode t = pack (fst (lower t)) (snd (lower t))

carry : (p : Board.standard ≡ Board.standard) (n : ℕ) (b : Bool) →
  subst Ticket p (lift (n , b)) ≡ lift (n , subst Board.Address p b)
carry p n b = fromPathP {A = λ i → Ticket (p i)}
                        (λ i → lift (n , subst-filler Board.Address p b i))

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module C = ClockWords.At X F gate
  module In {G : Type ℓ} (Γ : C.P.M.Con G) (x : G → X) (A : X → Type ℓ) where
    module S = C.P.Scope Γ x A
    module W = C.In Γ x A

    board : Bool → S.Form → Board.TwoPort
    board false z = fst (S.clocks z)
    board true z = snd (S.clocks z)

    clock : ∀ {a b} → W.Word a b → Bool → Board.standard ≡ Board.standard
    clock w false = cong (board false) (W.route w)
    clock w true = cong (board true) (W.route w)

    action : ∀ {a b} (w : W.Word a b) (ax bit : Bool) →
      subst Board.Address (clock w ax) bit ≡ W.wire-port bit (W.trace w ax)
    action w false bit = W.wire-port-correct w false bit
    action w true bit = W.wire-port-correct w true bit

    invol : (v : List Bool) (b : Bool) → W.wire-port (W.wire-port b v) v ≡ b
    invol v b with W.odd-swaps v | b
    ... | false | false = refl
    ... | false | true = refl
    ... | true | false = refl
    ... | true | true = refl

    incoming : ∀ {a b} (w : W.Word a b) (ax bit : Bool) →
      subst Board.Address (sym (clock w ax)) bit ≡ W.wire-port bit (W.trace w ax)
    incoming w ax bit =
      cong (subst Board.Address (sym (clock w ax))) (sym (action w ax new ∙ invol v bit))
      ∙ subst⁻Subst Board.Address (clock w ax) new
      where
      v = W.trace w ax
      new = W.wire-port bit v

    -- Read both outputs of the authored, rekeyed request at once. The
    -- remote is free to supply a different payload and address as reply.
    wire-request : ∀ {a b} (w : W.Word a b) (ax : Bool)
      (u v : ℕ) (old-warrant fresh-reply : Bool) →
      (encode (Resident.issued _ _ (clock w ax) (lift (u , old-warrant))) ,
       encode (Resident.replay _ _ (clock w ax) (lift (u , old-warrant)) (lift (v , fresh-reply)))) ≡
      (pack u (W.wire-port old-warrant (W.trace w ax)) ,
       pack v (W.wire-port fresh-reply (W.trace w ax)))
    wire-request w ax u v wo ri i =
      (cong encode (carry (clock w ax) u wo) ∙ cong (pack u) (action w ax wo)) i ,
      (cong encode (carry (sym (clock w ax)) v ri) ∙ cong (pack v) (incoming w ax ri)) i
