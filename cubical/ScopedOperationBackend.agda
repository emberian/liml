{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationBackend where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (inl; inr)
import ResidentProtocol as RP
import ResidentHandler as RH
import HandlerFrontier as HF
import ScopedOperation as SO

module Install {ℓ} (S : RP.Signature ℓ ℓ ℓ) (op : SO.Operation (RP.Signature.World S))
               (m : SO.One.Method S op) where
  module O = SO.One S op
  module P = O.P
  module E = O.E
  module H = RH.Between (SO.Extend S op) S

  private
    Reply : (w : P.World) → E.Command w → P.World → Type ℓ
    Reply w o z = Σ[ v ∈ E.Answer w o ] (E.next w o v ≡ z)

    local : (w : P.World) (o : E.Command w) → P.Program (Reply w o) w
    local w (inl o) = P.call o (λ v → P.ret (v , refl))
    local w (inr a) = P.bind (m w a) (λ z rr → P.ret ((z , rr) , fst (snd rr)))

  -- An inherited operation reports its actual native reply. The fresh
  -- operation reports the endpoint, reply, clock and law produced by this
  -- run of the method. Its returned clock is the next handler state.
  handler : H.Handler ℓ
  H.Handler.State handler x y = x ≡ y
  H.Handler.interpret handler {x} p o = P.move p (local x o)

  module U = H.Using handler

  finish : ∀ {i} {A : P.World → Type i} → U.Tail A A
  finish {A = A} x y p v = P.ret (subst A p v)

  private
    execute : ∀ {i x} {A : P.World → Type i} → E.Program A x → P.Program A x
    execute t = U.runWith t refl finish

    along : ∀ {i x y} {A : P.World → Type i} (t : E.Program A x) (p : x ≡ y) →
      U.runWith t p finish ≡ P.move p (execute t)
    along {A = A} t = J (λ y p → U.runWith t p finish ≡ P.move p (execute t))
      (sym (substRefl {B = P.Program A} (execute t)))

    dispatch : ∀ {i x} {A : P.World → Type i} (o : E.Command x)
      (f : (v : E.Answer x o) → E.Program A (E.next x o v)) →
      execute (E.call o f) ≡ P.bind (local x o) (λ z a → U.runWith (f (fst a)) (snd a) finish)
    dispatch {x = x} o f = cong (λ t → P.bind t (λ z a → U.runWith (f (fst a)) (snd a) finish))
      (substRefl {B = P.Program (Reply x o)} (local x o))

    fresh-case : ∀ {i x} {A : P.World → Type i} (a : SO.Operation.Arg op x)
      (f : (v : SO.View op x a) → E.Program A (E.next x (inr a) v)) →
      execute (E.call (inr a) f) ≡
      P.bind (m x a) (λ z rr → P.move (fst (snd rr)) (execute (f (z , rr))))
    fresh-case {x = x} a f = dispatch (inr a) f ∙ P.bind-assoc (m x a) _ _ ∙
      cong (P.bind (m x a)) (funExt (λ z → funExt (λ rr → along (f (z , rr)) (fst (snd rr)))))

  -- Installation implements all three lexical equations, including new
  -- calls whose continuations themselves invoke operations recursively.
  realizes : ∀ {i x} {A : P.World → Type i} (t : E.Program A x) →
    U.runWith t refl finish ≡ O.close m t
  realizes {A = A} = O.Characterization.unique A m execute
    (λ v → cong P.ret (substRefl {B = A} v)) (λ o f → dispatch (inl o) f) fresh-case

  realizes-along : ∀ {i x y} {A : P.World → Type i} (t : E.Program A x) (p : x ≡ y) →
    U.runWith t p finish ≡ P.move p (O.close m t)
  realizes-along t p = along t p ∙ cong (P.move p) (realizes t)

  module Backend {v d u e} (V : RP.Signature v d u) (K : RH.Between.Handler S V e) where
    module C = RH.Compose (SO.Extend S op) S V handler K
    module B = RH.Between.Using S V K
    module R = RP.Protocol V
    private module F = HF.Checkpoints V

    module Run {i j x y} {A : P.World → Type i} {Z : R.World → Type j}
      (t : E.Program A x) (h : B.State x y) (k : B.Tail A Z) where
      linked = C.Both.runWith t (x , refl , h)
        (λ a z (b , p , st) r → B.runWith (finish a b p r) st k)
      separate = B.runWith (O.close m t) h k

      execute-backend : linked ≡ separate
      execute-backend = C.fusion t refl h finish k ∙ cong (λ p → B.runWith p h k) (realizes t)

      receipts : R.Play linked ≃ R.Play separate
      receipts = pathToEquiv (cong R.Play execute-backend)

      receipt-result : (u : R.Play linked) →
        F.readAt linked u ≡ F.readAt separate (fst receipts u)
      receipt-result u i =
        F.readAt (execute-backend i) (R.receipt-path refl execute-backend u i)

      observations : ∀ {l} (Q : Σ R.World Z → Type l) → F.Obs linked Q ≃ F.Obs separate Q
      observations Q = pathToEquiv (cong (λ q → F.Obs q Q) execute-backend)

      prefixes : (n : ℕ) → F.Trace n linked ≃ F.Trace n separate
      prefixes n = pathToEquiv (cong (F.Trace n) execute-backend)

      remaining : (n : ℕ) (s : F.Trace n linked) →
        F.after n linked s ≡ F.after n separate (fst (prefixes n) s)
      remaining n s i = F.after n (execute-backend i)
        (transport-filler (cong (F.Trace n) execute-backend) s i)

    -- Starting at another base cut carries the already-installed program
    -- along the actual supplied path before giving it to the backend.
    linked-along : ∀ {i j x y z} {A : P.World → Type i} {Z : R.World → Type j}
      (t : E.Program A x) (p : x ≡ y) (h : B.State y z) (k : B.Tail A Z) →
      C.Both.runWith t (y , p , h)
        (λ a z (b , q , st) v → B.runWith (finish a b q v) st k) ≡
      B.runWith (P.move p (O.close m t)) h k
    linked-along t p h k =
      C.fusion t p h finish k ∙ cong (λ s → B.runWith s h k) (realizes-along t p)
