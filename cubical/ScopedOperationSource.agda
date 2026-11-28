{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationSource where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
import ResidentProtocol as RP
open RP.Signature using (World; Command; Answer; next)
open import ScopedOperation using (Operation; Extend; atEnd; View)
import ScopedOperation

-- A method is authored in the surrounding signature. Its client may
-- address that whole signature and the newly bound operation. Each reply
-- branch can introduce its own declaration at the world it actually reaches.
data Source {ℓ} : (S : RP.Signature ℓ ℓ ℓ) → (World S → Type ℓ) → World S → Type (ℓ-suc ℓ) where
  pure : ∀ {S A w} → A w → Source S A w
  ask : ∀ {S A w} (o : Command S w) →
    ((v : Answer S w o) → Source S A (next S w o v)) → Source S A w
  declare : ∀ {S A w} (op : Operation (World S)) →
    ((u : World S) (a : Operation.Arg op u) → Source S (atEnd op u a) u) →
    Source (Extend S op) A w → Source S A w

compile : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A : World S → Type ℓ} {w} →
  Source S A w → RP.Protocol.Program S A w
compile (pure x) = RP.Protocol.ret x
compile (ask o f) = RP.Protocol.call o (λ v → compile (f v))
compile (declare {S = S} op m client) =
  ScopedOperation.One.close S op (λ u a → compile (m u a)) (compile client)

compile-declare : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A : World S → Type ℓ} {w}
  (op : Operation (World S)) (m : (u : World S) (a : Operation.Arg op u) → Source S (atEnd op u a) u)
  (client : Source (Extend S op) A w) →
  compile (declare op m client) ≡
  ScopedOperation.One.close S op (λ u a → compile (m u a)) (compile client)
compile-declare op m client = refl

-- Primitive trees embed into the lexical language with the same commands,
-- dependent replies and continuations beneath each request.
from-program : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A : World S → Type ℓ} {w} →
  RP.Protocol.Program S A w → Source S A w
from-program (RP.Protocol.ret x) = pure x
from-program (RP.Protocol.call o k) = ask o (λ v → from-program (k v))

compile-program : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A : World S → Type ℓ} {w}
  (p : RP.Protocol.Program S A w) → compile (from-program p) ≡ p
compile-program (RP.Protocol.ret x) = refl
compile-program (RP.Protocol.call o k) i = RP.Protocol.call o (λ v → compile-program (k v) i)

-- Keep the world fixed while inserting or exchanging locally bound commands.
-- Every resident signature decomposes into these fields.
module Renaming {ℓ} (W : Type ℓ) where
  record Row : Type (ℓ-suc ℓ) where
    field
      Cmd : W → Type ℓ
      Ans : (w : W) → Cmd w → Type ℓ
      dest : (w : W) (o : Cmd w) → Ans w o → W
  open Row
  sig : Row → RP.Signature ℓ ℓ ℓ
  RP.Signature.World (sig R) = W
  RP.Signature.Command (sig R) = Cmd R
  RP.Signature.Answer (sig R) = Ans R
  RP.Signature.next (sig R) = dest R

  ext : Row → Operation W → Row
  Cmd (ext R op) = RP.Signature.Command (Extend (sig R) op)
  Ans (ext R op) = RP.Signature.Answer (Extend (sig R) op)
  dest (ext R op) = RP.Signature.next (Extend (sig R) op)

  -- Transposition exchanges two adjacent declarations over the same world.
  -- Lifting either renaming under another binder fixes its own fresh command.
  data Ren : Row → Row → Type (ℓ-suc ℓ) where
    insert : (R : Row) (op : Operation W) → Ren R (ext R op)
    transpose : (R : Row) (a b : Operation W) → Ren (ext (ext R a) b) (ext (ext R b) a)
    lift-ren : ∀ {R T} (f : Ren R T) (op : Operation W) → Ren (ext R op) (ext T op)

  send : ∀ {R T w} → Ren R T → Cmd R w → Cmd T w
  send (insert R op) o = inl o
  send (transpose R a b) (inl (inl o)) = inl (inl o)
  send (transpose R a b) (inl (inr x)) = inr x
  send (transpose R a b) (inr y) = inl (inr y)
  send (lift-ren f op) (inl o) = inl (send f o)
  send (lift-ren f op) (inr a) = inr a

  -- Transposition changes the two command tags. Each command still receives
  -- its own dependent answer and resumes at the same successor.
  resume : ∀ {k R T w} (f : Ren R T) {P : W → Type k} (o : Cmd R w) →
    ((v : Ans R w o) → P (dest R w o v)) →
    (v : Ans T w (send f o)) → P (dest T w (send f o) v)
  resume (insert R op) o k = k
  resume (transpose R a b) (inl (inl o)) k = k
  resume (transpose R a b) (inl (inr x)) k = k
  resume (transpose R a b) (inr y) k = k
  resume (lift-ren f op) {P = P} (inl o) = resume f {P = P} o
  resume (lift-ren f op) (inr a) k = k

  resume-map : ∀ {k l R T w} (f : Ren R T) {P : W → Type k} {Q : W → Type l}
    (h : ∀ z → P z → Q z) (o : Cmd R w) (k : (v : Ans R w o) → P (dest R w o v))
    (u : Ans T w (send f o)) →
    resume f {P = Q} o (λ v → h _ (k v)) u ≡ h _ (resume f {P = P} o k u)
  resume-map (insert R op) h o k u = refl
  resume-map (transpose R a b) h (inl (inl o)) k u = refl
  resume-map (transpose R a b) h (inl (inr x)) k u = refl
  resume-map (transpose R a b) h (inr y) k u = refl
  resume-map (lift-ren f op) {P} {Q} h (inl o) = resume-map f {P = P} {Q = Q} h o
  resume-map (lift-ren f op) h (inr a) k u = refl

  rename : ∀ {R T A w} → Ren R T → Source (sig R) A w → Source (sig T) A w
  rename f (pure v) = pure v
  rename {T = T} {A} f (ask o k) =
    ask (send f o) (resume f {P = Source (sig T) A} o (λ v → rename f (k v)))
  rename f (declare op m c) = declare op (λ w a → rename f (m w a)) (rename (lift-ren f op) c)

  module P (R : Row) = RP.Protocol (sig R)
  rename-program : ∀ {k R T} {A : W → Type k} {w} → Ren R T → P.Program R A w → P.Program T A w
  rename-program f (RP.Protocol.ret x) = RP.Protocol.ret x
  rename-program {T = T} {A} f (RP.Protocol.call o k) =
    RP.Protocol.call (send f o) (resume f {P = P.Program T A} o (λ v → rename-program f (k v)))

  rename-program-bind : ∀ {k l R T} {A : W → Type k} {B : W → Type l} {w}
    (f : Ren R T) (p : P.Program R A w) (k : ∀ y → A y → P.Program R B y) →
    rename-program f (P.bind R p k) ≡ P.bind T (rename-program f p) (λ z v → rename-program f (k z v))
  rename-program-bind f (RP.Protocol.ret x) k = refl
  rename-program-bind {T = T} {A} {B} f (RP.Protocol.call o h) k =
    cong (RP.Protocol.call (send f o)) (funExt λ u →
       cong (λ ks → resume f {P = P.Program T B} o ks u)
            (funExt (λ v → rename-program-bind f (h v) k))
       ∙ resume-map f {P = P.Program T A} {Q = P.Program T B}
         (λ z t → P.bind T t (λ y v → rename-program f (k y v))) o (λ v → rename-program f (h v)) u)

  rename-program-move : ∀ {k R T} {A : W → Type k} {x y}
    (f : Ren R T) (e : x ≡ y) (t : P.Program R A x) →
    rename-program f (P.move R e t) ≡ P.move T e (rename-program f t)
  rename-program-move {R = R} {T = T} {A} f e t =
    J (λ y q → rename-program f (P.move R q t) ≡ P.move T q (rename-program f t))
      (cong (rename-program f) (substRefl {B = P.Program R A} t) ∙
       sym (substRefl {B = P.Program T A} (rename-program f t))) e

  module I (R : Row) (op : Operation W) = ScopedOperation.One (sig R) op

  -- Renaming a closed declaration agrees with independently renaming its
  -- method and its client. The fresh case transports along the actual reply.
  rename-program-close : ∀ {k R T} {A : W → Type k} {w}
    (f : Ren R T) (op : Operation W) (m : I.Method R op) (p : P.Program (ext R op) A w) →
    rename-program f (I.close R op m p) ≡ I.close T op (λ u a → rename-program f (m u a)) (rename-program (lift-ren f op) p)
  rename-program-close f op m (RP.Protocol.ret v) = refl
  rename-program-close {R = R} {T} {A} f op m (RP.Protocol.call (inl o) k) =
    cong (RP.Protocol.call (send f o)) (funExt λ v →
      cong (λ ks → resume f {P = P.Program T A} o ks v) (funExt λ u → rename-program-close f op m (k u))
      ∙ resume-map f {P = P.Program (ext T op) A} {Q = P.Program T A}
        (λ z → I.close T op (λ u a → rename-program f (m u a))) o (λ u → rename-program (lift-ren f op) (k u)) v)
  rename-program-close {R = R} {T} {A} {w} f op m (RP.Protocol.call (inr a) k) =
    rename-program-bind f (m w a) _ ∙ cong (P.bind T (rename-program f (m w a))) (funExt λ z → funExt λ rr →
      rename-program-move f (fst (snd rr)) (I.close R op m (k (z , rr))) ∙
      cong (P.move T (fst (snd rr))) (rename-program-close f op m (k (z , rr))))

  sound : ∀ {R T A w} (f : Ren R T) (p : Source (sig R) A w) →
    compile (rename f p) ≡ rename-program f (compile p)
  sound f (pure v) = refl
  sound {T = T} {A} f (ask o k) = cong (RP.Protocol.call (send f o)) (funExt λ v →
    sym (resume-map f {P = Source (sig T) A} {Q = P.Program T A} (λ _ → compile) o (λ u → rename f (k u)) v)
    ∙ cong (λ ks → resume f {P = P.Program T A} o ks v) (funExt λ u → sound f (k u)))
  sound {T = T} f (declare op m c) =
    cong₂ (I.close T op) (funExt λ w → funExt λ a → sound f (m w a)) (sound (lift-ren f op) c)
    ∙ sym (rename-program-close f op (λ w a → compile (m w a)) (compile c))

row : ∀ {ℓ} (S : RP.Signature ℓ ℓ ℓ) → Renaming.Row (RP.Signature.World S)
Renaming.Row.Cmd (row S) = RP.Signature.Command S
Renaming.Row.Ans (row S) = RP.Signature.Answer S
Renaming.Row.dest (row S) = RP.Signature.next S

weaken : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A w} (op : Operation (RP.Signature.World S)) →
         Source S A w → Source (Extend S op) A w
weaken {S = S} op = Renaming.rename _ (Renaming.insert (row S) op)

module CompileWeaken {ℓ} (S : RP.Signature ℓ ℓ ℓ) (op : Operation (RP.Signature.World S)) where
  private
    module R = Renaming (RP.Signature.World S)
    module I = ScopedOperation.One S op
    rename-program-weaken : ∀ {k} {A : RP.Signature.World S → Type k} {w} (p : RP.Protocol.Program S A w) →
      R.rename-program (R.insert (row S) op) p ≡ I.weaken p
    rename-program-weaken (RP.Protocol.ret v) = refl
    rename-program-weaken (RP.Protocol.call o k) i = RP.Protocol.call (inl o) (λ v → rename-program-weaken (k v) i)
  compile-weaken : ∀ {A w} (p : Source S A w) → compile (weaken op p) ≡ I.weaken (compile p)
  compile-weaken p = R.sound (R.insert (row S) op) p ∙ rename-program-weaken (compile p)

module Declaration {ℓ} (S : RP.Signature ℓ ℓ ℓ) (op : Operation (World S)) where
  module O = ScopedOperation.One S op
  module P = O.P
  module E = O.E

  Method : Type (ℓ-suc ℓ)
  Method = (u : World S) (a : Operation.Arg op u) → Source S (atEnd op u a) u

  inherited : ∀ {A w} (m : Method) (c : Command S w)
    (k : (r : Answer S w c) → Source (Extend S op) A (next S w c r)) →
    compile (declare op m (ask (inl c) k)) ≡ P.call c (λ r → compile (declare op m (k r)))
  inherited m c k = refl

  fresh : ∀ {A w} (m : Method) (a : Operation.Arg op w)
    (k : (v : View op w a) → Source (Extend S op) A (E.next w (inr a) v)) →
    compile (declare op m (ask (inr a) k)) ≡ P.bind (compile (m w a))
      (λ z rr → P.move (fst (snd rr)) (compile (declare op m (k (z , rr)))))
  fresh m a k = refl

  close-inherit : ∀ {A w} (m : Method) (t : Source S A w) →
    compile (declare op m (weaken op t)) ≡ compile t
  close-inherit m t =
    cong (O.close (λ u a → compile (m u a))) (CompileWeaken.compile-weaken S op t) ∙
    O.close-weaken (λ u a → compile (m u a)) (compile t)

-- Crossing a declaration shifts every free operation in the continuation
-- before substituting under the binder. Nested declarations remain syntax.
bind : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A B : World S → Type ℓ} {w} →
  Source S A w → ((z : World S) → A z → Source S B z) → Source S B w
bind (pure x) k = k _ x
bind (ask c f) k = ask c (λ r → bind (f r) k)
bind (declare {S = S} op m t) k =
  declare op m (bind t (λ z x → weaken op (k z x)))

compile-bind : ∀ {ℓ} {S : RP.Signature ℓ ℓ ℓ} {A B : World S → Type ℓ} {w}
  (t : Source S A w) (k : (z : World S) → A z → Source S B z) →
  compile (bind t k) ≡ RP.Protocol.bind S (compile t) (λ z x → compile (k z x))
compile-bind (pure x) k = refl
compile-bind (ask c f) k i = RP.Protocol.call c (λ r → compile-bind (f r) k i)
compile-bind {S = S} (declare op m t) k =
  cong (O.close method) (compile-bind t inner) ∙
  O.close-bind method (compile t) (λ z x → compile (inner z x)) ∙
  cong (O.P.bind (O.close method (compile t)))
       (funExt λ z → funExt λ x → Declaration.close-inherit S op m (k z x))
  where
  module O = ScopedOperation.One S op
  method = λ u a → compile (m u a)
  inner = λ z x → weaken op (k z x)
