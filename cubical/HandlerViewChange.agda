{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerViewChange where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import ProtocolInitiality
import ResidentHandler as RH

-- Embed the original one-request view change, including its chosen path
-- at the reply, into the stateful, many-request handler interpretation.
module For {w c r v d u a b : Level} (S : RP.Signature w c r) (T : RP.Signature v d u)
           (A : RP.Signature.World S → Type a) (B : RP.Signature.World T → Type b) where
  module L = RP.Protocol S
  module R = RP.Protocol T
  module H = RH.Between S T

  module Along (world : L.World → R.World)
               (command : (x : L.World) → L.Command x → R.Command (world x))
               (rebuild : (x : L.World) (o : L.Command x) → R.Answer (world x) (command x o) → L.Answer x o)
               (square : (x : L.World) (o : L.Command x) (u : R.Answer (world x) (command x o))
                        → world (L.next x o (rebuild x o u)) ≡ R.next (world x) (command x o) u)
               (result : (x : L.World) → A x → B (world x)) where
    module Old = ProtocolInitiality.ViewChange.Along S T A B world command rebuild square result

    State : L.World → R.World → Type v
    State x y = world x ≡ y

    Reply : (x : L.World) → L.Command x → R.World → Type (ℓ-max r v)
    Reply x o y = Σ[ a ∈ L.Answer x o ] State (L.next x o a) y

    ask : (x : L.World) (o : L.Command x) → R.Program (Reply x o) (world x)
    ask x o = R.call (command x o) (λ u → R.ret (rebuild x o u , square x o u))

    handler : H.Handler v
    H.Handler.State handler = State
    H.Handler.interpret handler {x} e o = subst (R.Program (Reply x o)) e (ask x o)

    module New = H.Using handler

    done : New.Tail A B
    done x y e a = R.ret (subst B e (result x a))

    private
      slide : ∀ {x y} (p : L.Program A x) (s : State x y)
        → New.runWith p s done ≡ R.move {A = B} s (New.runWith p refl done)
      slide p s = J (λ y s → New.runWith p s done ≡ R.move {A = B} s (New.runWith p refl done))
                    (sym (substRefl {B = R.Program B} (New.runWith p refl done))) s

    original : ∀ {x} (p : L.Program A x) → New.runWith p refl done ≡ Old.change p
    original (L.ret a) = cong R.ret (substRefl {B = B} (result _ a))
    original {x} (L.call o f) =
      cong (λ q → R.bind q (λ _ (a , s) → New.runWith (f a) s done))
           (substRefl {B = R.Program (Reply x o)} (ask x o))
      ∙ cong (R.call (command x o)) (funExt λ a →
          slide (f (rebuild x o a)) (square x o a)
          ∙ cong (R.move {A = B} (square x o a)) (original (f (rebuild x o a))))
