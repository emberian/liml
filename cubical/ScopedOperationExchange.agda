{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationExchange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sum.Base using (inl; inr)
import ResidentProtocol as RP
import ScopedOperation as O

-- These two declaration bodies are both written in S. A declaration whose
-- body calls the other operation has a different type and needs its actual
-- enclosing scope. The client may call either operation in any order.
module Independent {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) where

  module P = RP.Protocol S
  module A = O.One S a
  module B = O.One S b
  module AB = O.One (O.Extend S a) b
  module BA = O.One (O.Extend S b) a

  private variable
    i : Level
    R : P.World → Type i
    w : P.World

  exchange : AB.E.Program R w → BA.E.Program R w
  exchange (AB.E.ret v) = BA.E.ret v
  exchange (AB.E.call (inl (inl u)) k) = BA.E.call (inl (inl u)) (λ r → exchange (k r))
  exchange (AB.E.call (inl (inr x)) k) = BA.E.call (inr x) (λ r → exchange (k r))
  exchange (AB.E.call (inr y) k) = BA.E.call (inl (inr y)) (λ r → exchange (k r))

  private
    -- Eliminating a declaration from a program moved to the actual cut
    -- carries the interpreted program along that very path.
    module Push {S' : RP.Signature ℓ ℓ ℓ} (o : O.Operation (RP.Signature.World S'))
                (m : O.One.Method S' o) where
      module M = O.One S' o

      move-close : ∀ {i} {R : M.P.World → Type i} {x y} (p : x ≡ y) (t : M.E.Program R x) →
        M.close m (M.E.move p t) ≡ M.P.move p (M.close m t)
      move-close {R = R} p t = J (λ y p → M.close m (M.E.move p t) ≡ M.P.move p (M.close m t))
        (cong (M.close m) (substRefl {B = M.E.Program R} t) ∙ sym (substRefl {B = M.P.Program R} (M.close m t))) p

      splice : ∀ {i j} {D : M.P.World → Type i} {R : M.P.World → Type j}
        {w} (u : M.P.Program D w) (k : (z : M.P.World) → D z → M.E.Program R z) →
        M.close m (M.E.bind (M.weaken u) k) ≡ M.P.bind u (λ z s → M.close m (k z s))
      splice u k = M.close-bind m (M.weaken u) k ∙
        cong (λ t → M.P.bind t (λ z s → M.close m (k z s))) (M.close-weaken m u)

  module Methods (ma : A.Method) (mb : B.Method) where
    left : AB.E.Program R w → P.Program R w
    left t = A.close ma (AB.close (λ w y → A.weaken (mb w y)) t)
    right : BA.E.Program R w → P.Program R w
    right t = B.close mb (BA.close (λ w x → B.weaken (ma w x)) t)

    private
      module PA = Push {S' = S} a ma
      module PB = Push {S' = S} b mb

    independent-order : (t : AB.E.Program R w) → left t ≡ right (exchange t)
    independent-order (AB.E.ret v) = refl
    independent-order (AB.E.call (inl (inl u)) k) i =
      P.call u (λ v → independent-order (k v) i)
    independent-order {w = w} (AB.E.call (inl (inr x)) k) =
      cong (P.bind (ma w x)) (funExt λ z → funExt λ rr →
        cong (P.move (fst (snd rr))) (independent-order (k (z , rr))) ∙
        sym (PB.move-close (fst (snd rr)) (BA.close (λ w x → B.weaken (ma w x)) (exchange (k (z , rr)))))) ∙
      sym (PB.splice (ma w x) _)
    independent-order {w = w} (AB.E.call (inr y) k) =
      PA.splice (mb w y) _ ∙
      cong (P.bind (mb w y)) (funExt λ z → funExt λ rr →
        PA.move-close (fst (snd rr)) (AB.close (λ w y → A.weaken (mb w y)) (k (z , rr))) ∙
        cong (P.move (fst (snd rr))) (independent-order (k (z , rr))))

    -- A complete old receipt is sent to a receipt of the exchanged program.
    -- Its final value follows the dependent path of final worlds.
    module Receipt (t : AB.E.Program R w) (ρ : P.Play (left t)) where
      exchange-play = P.moved-play refl (independent-order t) ρ
      exchange-end = P.end-path refl (independent-order t) ρ
      exchange-result = P.value-path refl (independent-order t) ρ

module Symmetry {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) where
  module Forward = Independent S a b
  module Backward = Independent S b a

  roundtrip : ∀ {i} {R : Forward.P.World → Type i} {w} (t : Forward.AB.E.Program R w) →
    Backward.exchange (Forward.exchange t) ≡ t
  roundtrip (Forward.AB.E.ret v) = refl
  roundtrip (Forward.AB.E.call (inl (inl u)) k) i = Forward.AB.E.call (inl (inl u)) (λ r → roundtrip (k r) i)
  roundtrip (Forward.AB.E.call (inl (inr x)) k) i = Forward.AB.E.call (inl (inr x)) (λ r → roundtrip (k r) i)
  roundtrip (Forward.AB.E.call (inr y) k) i = Forward.AB.E.call (inr y) (λ r → roundtrip (k r) i)

exchange-equivalence : ∀ {ℓ i} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) {R : RP.Signature.World S → Type i} {w} →
  RP.Protocol.Program (O.Extend (O.Extend S a) b) R w ≃
  RP.Protocol.Program (O.Extend (O.Extend S b) a) R w
exchange-equivalence S a b = isoToEquiv (iso (Independent.exchange S a b)
  (Independent.exchange S b a) (Symmetry.roundtrip S b a) (Symmetry.roundtrip S a b))
