{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandlerFusionFinite where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import ResidentHandler as H
import InteractionHandler as IH
open import InteractionMachine using (Live; offer; react; module Install)
open RP.Signature

-- Installing a return forwards both projections of the actual live tail.
prefix-return : ∀ {ℓ a} (S : RP.Signature ℓ ℓ ℓ) {A : World S → Type a} {x}
  (v : A x) (k : (y : World S) → A y → Live S y) →
  Install.prefix S (RP.Protocol.ret v) k ≡ k x v
offer (prefix-return S v k i) = offer (k _ v)
react (prefix-return S v k i) a = react (k _ v) a

prefix-bind : ∀ {ℓ a b} (S : RP.Signature ℓ ℓ ℓ) {A : World S → Type a} {B : World S → Type b} {x}
  (p : RP.Protocol.Program S A x) (g : (y : World S) → A y → RP.Protocol.Program S B y)
  (k : (y : World S) → B y → Live S y) →
  Install.prefix S (RP.Protocol.bind S p g) k ≡ Install.prefix S p (λ y v → Install.prefix S (g y v) k)
prefix-bind S (RP.Protocol.ret v) g k = sym (prefix-return S v (λ y w → Install.prefix S (g y w) k))
offer (prefix-bind S (RP.Protocol.call o f) g k i) = o
react (prefix-bind S (RP.Protocol.call o f) g k i) a = prefix-bind S (f a) g k i

module With {ℓ} {T V : RP.Signature ℓ ℓ ℓ} (B : IH.Adapter T V) where
  module Src = RP.Protocol T
  module Dst = RP.Protocol V
  module RB = IH.Run B
  module TV = H.Between.Using T V (IH.Adapter.finite B)
  open IH.Adapter B using (Memory; resolve)

  -- Peel any finite destination prefix off the solver's real residual.
  -- Its continuation may itself perform work before returning an entry.
  run-bind : ∀ {a} {X : World V → Type a} {v} (p : Dst.Program X v)
    (k : (z : World V) → X z → Dst.Program RB.Entries z) →
    RB.Exec.U.run (Dst.bind p k) ≡ Install.prefix V p (λ z u → RB.Exec.U.run (k z u))
  run-bind (Dst.ret u) k = sym (prefix-return V u (λ z x → RB.Exec.U.run (k z x)))
  offer (run-bind (Dst.call o f) k i) = o
  react (run-bind (Dst.call o f) k i) a = run-bind (f a) k i

  react-prefix : ∀ {s t} (m : Live T s) (w : Memory s t) (b : Dst.Answer t (IH.Adapter.expose B w (offer m))) →
    react (RB.mount m w) b ≡ Install.prefix V (resolve w (offer m) b)
      (λ _ (a , w′) → RB.mount (react m a) w′)
  react-prefix m w b = run-bind (resolve w (offer m) b)
    (λ _ (a , w′) → Dst.ret (_ , react m a , w′))

  -- The two mountings agree on the whole live object. A reply may change
  -- both cuts and the adapter's memory before the next source branch starts.
  mount-prefix : ∀ {a} {X : World T → Type a} {t z} (p : Src.Program X t)
    (k : (y : World T) → X y → Live T y) (w : Memory t z) →
    RB.mount (Install.prefix T p k) w ≡
    Install.install V (TV.runWith p w (λ y _ w′ x → Dst.ret (RB.mount (k y x) w′)))
  mount-prefix (Src.ret x) k w =
    cong (λ m → RB.mount m w) (prefix-return T x k) ∙ sym (Install.install-return V (RB.mount (k _ x) w))
  offer (mount-prefix (Src.call o f) k w i) = IH.Adapter.expose B w o
  react (mount-prefix (Src.call o f) k w i) b = (
    react-prefix (Install.prefix T (Src.call o f) k) w b ∙
    cong (Install.prefix V (resolve w o b))
      (funExt λ z → funExt λ { (a , w′) → mount-prefix (f a) k w′ }) ∙
    sym (Install.install-bind V (resolve w o b)
      (λ _ (a , w′) → TV.runWith (f a) w′ (λ y _ w″ x → Dst.ret (RB.mount (k y x) w″))))) i
