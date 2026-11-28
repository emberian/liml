{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandlerFusion where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentProtocol as RP
import ResidentHandler as H
import InteractionMachine as I
import InteractionFeedback as G
import InteractionHandlerFusionFinite as Bridge
import InteractionHandler as A
open RP.Signature
open A.Adapter
open I.Live

module Compose {ℓ} {S T V : RP.Signature ℓ ℓ ℓ} (L : A.Adapter S T) (R : A.Adapter T V) where
  private
    module P = RP.Protocol S
    module M = RP.Protocol T
    module N = RP.Protocol V
    module Right = H.Between.Using T V (finite R)
    module Algebra = H.Compose S T V (finite L) (finite R)
    module DL = A.Run L
    module DR = A.Run R

  -- The successor includes the *actual* middle cut reached by the two
  -- repair procedures and both private residual states at that cut.
  fused : A.Adapter S V
  Memory fused = H.Between.Handler.State Algebra.composed
  expose fused (t , h , k) o = expose R k (expose L h o)
  resolve fused {s} (t , h , k) o u =
    N.bind (resolve R k (expose L h o) u) λ _ (b , k′) →
      Right.runWith (resolve L h o b) k′
        (λ t′ _ k″ (a , h′) → N.ret (a , t′ , h′ , k″))

  -- Compiling the guarded adapters agrees definitionally on each finite
  -- interpretation with the existing stateful resident-handler compiler.
  finite-agrees : ∀ {s z} (k : Memory fused s z) (o : Command S s) →
    H.Between.Handler.interpret (finite fused) k o ≡
    H.Between.Handler.interpret Algebra.composed k o
  finite-agrees (_ , _ , _) _ = refl

  finite-path : finite fused ≡ Algebra.composed
  H.Between.Handler.State (finite-path i) = Memory fused
  H.Between.Handler.interpret (finite-path i) k o = finite-agrees k o i

  private
    module Left = H.Between.Using S T (finite L)
    module Compiled = H.Between.Using S V (finite fused)

  -- The finite resident interpreter and the guarded live interpreter
  -- share the compiler. This law applies to arbitrary dependent result
  -- types and effectful tails, including programs installed at a cut.
  programs : ∀ {a b c s t z} {X : World S → Type a} {Y : World T → Type b} {Z : World V → Type c}
    (p : P.Program X s) (h : Memory L s t) (k : Memory R t z)
    (f : Left.Tail X Y) (g : Right.Tail Y Z) →
    Compiled.runWith p (t , h , k) (λ s z (t , h , k) x → Right.runWith (f s t h x) k g)
      ≡ Right.runWith (Left.runWith p h f) k g
  programs p h k f g =
    (λ i → H.Between.Using.runWith S V (finite-path i) p (_ , h , k)
       (λ s z (t , h , k) x → Right.runWith (f s t h x) k g))
    ∙ Algebra.fusion p h k f g

  module Both = A.Run fused
  module Finite = Algebra

  nested : ∀ {z} → Both.Entries z → I.Live V z
  nested (_ , m , t , h , k) = DR.mount (DL.mount m h) k

  private
    module LF = Bridge.With L
    module RF = Bridge.With R

  -- These equations hold at arbitrary residual programs. In particular,
  -- the outer repair may be interrupted before it has chosen the middle
  -- reply, or the middle repair before it has chosen a source reaction.
  module AtSource {s} (m : I.Live S s) where
    MiddleReply = Reply L s (offer m)
    EndReply = Reply fused s (offer m)

    after-middle : (t : World T) → MiddleReply t → I.Live T t
    after-middle _ (a , h) = DL.mount (react m a) h

    after-end : (z : World V) → EndReply z → I.Live V z
    after-end _ (a , t , h , k) = DR.mount (DL.mount (react m a) h) k

    pair-states : Right.Tail MiddleReply EndReply
    pair-states t z k (a , h) = N.ret (a , t , h , k)

    lower : ∀ {t z} → M.Program MiddleReply t → Memory R t z → N.Program EndReply z
    lower p k = Right.runWith p k pair-states

    -- Any suffix of a middle repair can itself run arbitrary effects
    -- through the outer adapter before returning the resolved source reply.
    middle : ∀ {t z} (p : M.Program MiddleReply t) (k : Memory R t z) →
      DR.mount (I.Install.prefix T p after-middle) k ≡ I.Install.prefix V (lower p k) after-end
    middle p k =
      RF.mount-prefix p after-middle k
      ∙ sym (cong (I.Install.install V) (Right.target-bind p k pair-states finish))
      ∙ I.Install.install-bind V (lower p k) finish
      ∙ cong (I.Install.prefix V (lower p k))
        (funExt λ z → funExt λ answer → I.Install.install-return V (after-end z answer))
      where finish = λ z answer → N.ret (after-end z answer)

    module Inside {t} (o : Command T t)
      (continue : (b : Answer T t o) → M.Program MiddleReply (next T t o b)) where
      proceed : (z : World V) → Reply R t o z → N.Program EndReply z
      proceed _ (b , k′) = lower (continue b) k′

      attached : (z : World V) → Reply R t o z → I.Live V z
      attached _ (b , k′) = DR.mount (I.Install.prefix T (continue b) after-middle) k′

      -- A middle resolver exposed command o. Its own outer resolver
      -- has already consumed some external replies and is now at p.
      -- Both the reply branch and the remaining resident are preserved.
      in-flight : ∀ {z} (p : N.Program (Reply R t o) z) →
        I.Install.prefix V p attached ≡ I.Install.prefix V (N.bind p proceed) after-end
      in-flight p = cong (I.Install.prefix V p)
        (funExt λ z → funExt λ { (b , k′) → middle (continue b) k′ })
        ∙ sym (Bridge.prefix-bind V p proceed after-end)

    module Outer {t} (h : Memory L s t) where
      head = expose L h (offer m)
      handoff : (z : World V) → Reply R t head z → N.Program EndReply z
      handoff _ (b , k′) = lower (resolve L h (offer m) b) k′

      waiting : (z : World V) → Reply R t head z → I.Live V z
      waiting _ (b , k′) = DR.mount (react (DL.mount m h) b) k′

      -- The transformer accepts the actual remaining program, including
      -- all unfinished outer requests and the answer-indexed middle state.
      outer : ∀ {z} (p : N.Program (Reply R t head) z) →
        I.Install.prefix V p waiting ≡ I.Install.prefix V (N.bind p handoff) after-end
      outer p = cong (I.Install.prefix V p)
        (funExt λ z → funExt λ { (b , k′) →
           cong (λ tail → DR.mount tail k′) (LF.react-prefix m h b)
           ∙ middle (resolve L h (offer m) b) k′ })
        ∙ sym (Bridge.prefix-bind V p handoff after-end)

    entry : (z : World V) → EndReply z → N.Program Both.Entries z
    entry _ (a , t , h , k) = N.ret (_ , react m a , t , h , k)

    reenter : ∀ {z} (p : N.Program EndReply z) →
      I.Install.prefix V p after-end ≡ Both.Exec.plug nested (N.bind p entry)
    reenter p = sym
      (Both.Exec.installs nested (N.bind p entry)
       ∙ Bridge.prefix-bind V p entry (λ _ → nested)
       ∙ cong (I.Install.prefix V p) (funExt λ z → funExt λ { (a , t , h , k) →
           Bridge.prefix-return V (_ , react m a , t , h , k) (λ _ → nested) }))

  private
    solves : Both.Exec.Laws nested
    offer (solves (_ , m , t , h , k) i) = expose R k (expose L h (offer m))
    react (solves (_ , m , t , h , k) i) v =
      (RF.react-prefix (DL.mount m h) k v
       ∙ AtSource.Outer.outer m h (resolve R k (expose L h (offer m)) v)
       ∙ AtSource.reenter m (resolve fused (t , h , k) (offer m) v)) i

  -- Uniqueness of guarded solutions compares the entire coinductive
  -- future. Neither a global bound on repair length nor a common answer
  -- type at different cuts is needed.
  mounts : ∀ {s t z} (m : I.Live S s) (h : Memory L s t) (k : Memory R t z) →
    Both.mount m (t , h , k) ≡ DR.mount (DL.mount m h) k
  mounts m h k = sym (Both.Exec.unique nested solves (_ , m , _ , h , k))

  -- Every serialized finite callback returning a recursive entry can
  -- be reopened with the nested implementation and the same live tail.
  residual : ∀ {z} (p : N.Program Both.Entries z) →
    Both.Exec.U.run p ≡ I.Install.prefix V p (λ _ → nested)
  residual p = sym (Both.Exec.U.unique (Both.Exec.plug nested) (Both.Exec.extend nested solves) p)
    ∙ Both.Exec.installs nested p


  -- Capture the *reachable* fused callback, at this exact external cut,
  -- and execute the remaining transaction with the nested implementation.
  -- This includes cuts in the middle of an unfinished multi-request repair.
  reopen : ∀ {z} (b : N.Program Both.Entries z) (p : I.Cuts.Prefix (Both.Exec.U.run b)) →
    Σ[ r ∈ N.Program Both.Entries (I.Cuts.cut p) ]
      I.Install.prefix V r (λ _ → nested) ≡ I.Cuts.resume p
  reopen b p = fst saved , sym (residual (fst saved)) ∙ snd saved
    where saved = Both.Exec.capture b p

  -- Transfer an arbitrary outward event history through the live fusion
  -- equality. The resulting path compares the actual reached worlds
  -- *together with* the residents that can receive the next event there.
  sync-cut : ∀ {s t z} (m : I.Live S s) (h : Memory L s t) (k : Memory R t z)
    (p : I.Cuts.Prefix (Both.mount m (t , h , k))) →
    let q = subst I.Cuts.Prefix (mounts m h k) p in
    Path (Σ (World V) (I.Live V)) (I.Cuts.cut p , I.Cuts.resume p) (I.Cuts.cut q , I.Cuts.resume q)
  sync-cut {s} {t} m h k p i = I.Cuts.cut (travel i) , I.Cuts.resume (travel i)
    where travel = transport-filler (λ i → I.Cuts.Prefix (mounts m h k i)) p
