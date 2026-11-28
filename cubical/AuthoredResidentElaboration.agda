{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentElaboration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import AuthoredResidentSyntax as F
import InternalOperationResident as Resident
import ScopedOperation as O
import ScopedOperationSource as Lex

open Resident.Example using (module M; module P; R; V; Answer; Wire; query; both; left; right; captured-key)
module Packet = Resident.Heterogeneous

-- Interpret a source stack by open target variables. Under a request the
-- newest slot receives its badge and the next slot receives its ticket.
record Stack (G : Type) (n : ℕ) : Type₁ where
  constructor stack
  field
    env : G → F.Env n
    lookup : (v : F.Slot n) → V G Bool (λ g → env g v)
open Stack

extend : ∀ {G n x} → V G Bool x → Stack G n → Stack G (suc n)
env (extend {x = x} t Γ) g = F.push (x g) (env Γ g)
lookup (extend t Γ) F.here = t
lookup (extend t Γ) (F.there v) = lookup Γ v

weaken : ∀ {G n} {A : G → Type} → Stack G n → Stack (Σ G A) n
env (weaken Γ) p = env Γ (fst p)
lookup (weaken Γ) v = M.wk (lookup Γ v)

post : ∀ {n} → F.Env n → Answer → F.Env (suc (suc n))
post γ (t , flag) = F.push (lower flag) (F.push t γ)

received : ∀ {G n} → Stack G n → Stack (Σ G (λ _ → Answer)) (suc (suc n))
received Γ = extend (M.from-flag (right M.top)) (extend (left M.top) (weaken Γ))

value : ∀ {G n} (Γ : Stack G n) (e : F.Expr n) → V G Bool (λ g → F.read e (env Γ g))
value Γ (F.lit b) = M.key b
value Γ (F.ref v) = lookup Γ v
value {G} Γ (F.mux b t f) =
  subst (V G Bool) (funExt (λ g → chooses (env Γ g)))
    (M.select (M.to-flag (value Γ b)) (value Γ t) (value Γ f))
  where
  chooses : ∀ γ → M.pick (lift (F.read b γ)) (F.read t γ) (F.read f γ) ≡ F.read (F.mux b t f) γ
  chooses γ with F.read b γ
  ... | true = refl
  ... | false = refl

request : ∀ {n} → F.Wire n → F.Env n → Wire
request (F.wire w kind tag) γ = F.read w γ , F.read kind γ , F.read tag γ

wire : ∀ {G n} (Γ : Stack G n) (c : F.Wire n) → V G Wire (λ g → request c (env Γ g))
wire Γ (F.wire w kind tag) = both (value Γ w) (both (value Γ kind) (value Γ tag))

descriptor : F.Mode → Bool → M.Descriptor
descriptor F.scalar = captured-key false
descriptor F.packet = Packet.packet

descriptor-source : ∀ {G k} (s : F.Mode) → V G Bool k → V G M.Descriptor (λ g → descriptor s (k g))
descriptor-source F.scalar k = M.capture (M.raw (Resident.Example.spec false)) (M.extend-env M.empty-env k)
descriptor-source F.packet k = M.capture (M.raw (M.Descriptor.code (Packet.packet false))) (M.extend-env M.empty-env k)

argument : (s : F.Mode) (captured w v : Bool) → M.Op.Arg (descriptor s captured) w
argument F.scalar _ _ v = v , tt*
argument F.packet _ _ v = v , tt*

target : F.Mode → Bool → Bool → Bool
target F.scalar k a = k
target F.packet k a = a

-- This specializes only the public ABI. Every provider body below remains
-- a separate first-order program, including its intermediate requests.
packReply : (s : F.Mode) (k call a ticket badge : Bool) →
  O.atEnd (M.operation (descriptor s k)) call (argument s k call a) (target s k a)
packReply F.scalar k call a ticket badge = (ticket , tt*) , refl , lift badge , refl
packReply F.packet k call a ticket badge = ((a , ticket) , tt* , tt*) , refl , refl

module Method (s : F.Mode) (k call a : Bool) where
  Result = O.atEnd (M.operation (descriptor s k)) call (argument s k call a)

  interpret : ∀ {n} → F.Method n → F.Env n → (current : Bool) → P.Program Result current
  interpret (F.askM c m) γ current = P.call (request c γ) (λ r → interpret m (post γ r) (fst (request c γ)))
  interpret (F.ifM b m l) γ current with F.read b γ
  ... | true = interpret m γ current
  ... | false = interpret l γ current
  interpret (F.deliver tag t badge) γ current = P.call (query (F.read tag γ) (target s k a))
    (λ r → P.ret (packReply s k call a (F.read t (post γ r)) (F.read badge (post γ r))))

-- Each terminal request supplies a real response at the public destination.
-- This result is built inside the resident value language; the method can
-- read any earlier reply through the stack, including the newest one.
response : ∀ {G} {k w a t b : G → Bool} (s : F.Mode) → V G Bool k → V G Bool a → V G Bool t → V G Bool b →
  M.Value G (λ g → O.atEnd (M.operation (descriptor s (k g))) (w g)
    (argument s (k g) (w g) (a g)) (target s (k g) (a g)))
    (λ g → packReply s (k g) (w g) (a g) (t g) (b g))
response F.scalar k a t b = M.pair (both t M.unit) (M.pair (M.same k) (M.pair (M.to-flag b) (M.same k)))
response F.packet k a t b = M.pair (both (both a t) (both M.unit M.unit)) (M.pair (M.same a) (M.same a))

destination : ∀ {G k a} (s : F.Mode) → V G Bool k → V G Bool a → V G Bool (λ g → target s (k g) (a g))
destination F.scalar k a = k
destination F.packet k a = a

module Methods (s : F.Mode) where
  lower-method : ∀ {G n} {k w a x : G → Bool} (Γ : Stack G n) →
    V G Bool k → V G Bool a → (m : F.Method n) →
    M.Body G (λ _ → R) x (λ g → Method.Result s (k g) (w g) (a g))
  lower-method Γ k a (F.askM c m) = M.ask (wire Γ c) (lower-method (received Γ) (M.wk k) (M.wk a) m)
  lower-method Γ k a (F.ifM b m l) = M.branch (M.to-flag (value Γ b)) (lower-method Γ k a m) (lower-method Γ k a l)
  lower-method {w = w} Γ k a (F.deliver tag t badge) =
    M.ask (both (destination s k a) (both (M.key true) (value Γ tag)))
      (M.yield (response {w = λ y → w (fst y)} s (M.wk k) (M.wk a) (value (received Γ) t) (value (received Γ) badge)))

  exact : ∀ {G n} {k w a x : G → Bool} (Γ : Stack G n)
    (key : V G Bool k) (input : V G Bool a) (m : F.Method n) (g : G) →
    Lex.compile (M.run (lower-method {w = w} {x = x} Γ key input m) g) ≡
    Method.interpret s (k g) (w g) (a g) m (env Γ g) (x g)
  exact {w = w} Γ k a (F.askM c m) g i = P.call (request c (env Γ g))
    (λ r → exact {w = λ y → w (fst y)} {x = λ y → fst (request c (env Γ (fst y)))} (received Γ) (M.wk k) (M.wk a) m (g , r) i)
  exact Γ k a (F.ifM b m l) g with F.read b (env Γ g)
  ... | true = exact Γ k a m g
  ... | false = exact Γ k a l g
  exact Γ k a (F.deliver tag t badge) g = refl

-- A published method closes over the producer's lexical environment. When
-- invoked later, its two newest slots are the actual argument and call world.
driver : ∀ {n} (s : F.Mode) → F.Env n → Bool → Bool → F.Method (suc (suc n)) → (w : Bool) → M.Driver R w
driver F.scalar γ k a m w = M.driver (descriptor F.scalar k)
  (λ u x → Method.interpret F.scalar k u (fst x) m (F.push (fst x) (F.push u γ)) u) (a , tt*)
driver F.packet γ k a m w = M.driver (descriptor F.packet k)
  (λ u x → Method.interpret F.packet k u (fst x) m (F.push (fst x) (F.push u γ)) u) (a , tt*)

meaningP : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → P.Program (M.Driver R) w
meaningP (F.offer s key arg m) γ w = P.ret (driver s γ (F.read key γ) (F.read arg γ) m w)
meaningP (F.askP c p) γ w = P.call (request c γ) (λ r → meaningP p (post γ r) (fst (request c γ)))
meaningP (F.ifP b p q) γ w with F.read b γ
... | true = meaningP p γ w
... | false = meaningP q γ w

dispatch-semantics : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → P.Program M.Receipt w
dispatch-semantics p γ w = P.bind (meaningP p γ w) λ z d →
  P.bind (M.Driver.method d z (M.Driver.argument d)) λ end rr →
    P.ret (M.Driver.descriptor d , z , M.Driver.argument d , rr)

-- Both supported ABIs take one evidenced bit. Their response arities and
-- laws differ, so the equality used to publish a method stays at that ABI.
module Offers {G n} (Γ : Stack G n) {k a x : G → Bool}
  (key : V G Bool k) (arg : V G Bool a) (m : F.Method (suc (suc n))) where
  private
    Inputs : F.Mode → Type
    Inputs s = M.MethodInputs (λ g → descriptor s (k g))

    current : ∀ {s} → Inputs s → Bool
    current y = fst (snd y)

    unpack : (s : F.Mode) → Inputs s → Bool
    unpack F.scalar y = fst (snd (snd y))
    unpack F.packet y = fst (snd (snd y))

    unpacked : (s : F.Mode) → V (Inputs s) Bool (unpack s)
    unpacked F.scalar = left (right M.top)
    unpacked F.packet = left (right M.top)

    inputs : (s : F.Mode) → Stack (Inputs s) (suc (suc n))
    inputs s = extend (unpacked s) (extend (M.first {A = λ _ → Bool} {B = λ y z → M.Op.Arg (descriptor s (k (fst y))) z} M.top) (weaken Γ))

    input : (s : F.Mode) → M.Value G (λ g → M.Op.Arg (descriptor s (k g)) (x g)) (λ g → argument s (k g) (x g) (a g))
    input F.scalar = both arg M.unit
    input F.packet = both arg M.unit

    body : (s : F.Mode) → M.Body (Inputs s) (λ _ → R) (current {s})
      (λ y → O.atEnd (M.operation (descriptor s (k (fst y)))) (current {s} y) (snd (snd y)))
    body F.scalar = Methods.lower-method F.scalar {w = current {F.scalar}} {x = current {F.scalar}} (inputs F.scalar) (M.wk key) (unpacked F.scalar) m
    body F.packet = Methods.lower-method F.packet {w = current {F.packet}} {x = current {F.packet}} (inputs F.packet) (M.wk key) (unpacked F.packet) m

  publish : (s : F.Mode) → M.Body G (λ _ → R) x (λ _ z → M.Driver R z)
  publish s = M.offer (descriptor-source s key) (body s) (input s)

  exact : (s : F.Mode) (g : G) → Lex.compile (M.run (publish s) g) ≡ P.ret (driver s (env Γ g) (k g) (a g) m (x g))
  exact F.scalar g = cong (λ mm → P.ret {A = M.Driver R} (M.driver {R = R} {w = x g} (descriptor F.scalar (k g)) mm (argument F.scalar (k g) (x g) (a g))))
    (funExt λ w → funExt λ a → Methods.exact F.scalar {w = current {F.scalar}} {x = current {F.scalar}} (inputs F.scalar) (M.wk key) (unpacked F.scalar) m (g , w , a))
  exact F.packet g = cong (λ mm → P.ret {A = M.Driver R} (M.driver {R = R} {w = x g} (descriptor F.packet (k g)) mm (argument F.packet (k g) (x g) (a g))))
    (funExt λ w → funExt λ a → Methods.exact F.packet {w = current {F.packet}} {x = current {F.packet}} (inputs F.packet) (M.wk key) (unpacked F.packet) m (g , w , a))

producer : ∀ {G n} {w : G → Bool} (Γ : Stack G n) → F.Producer n → M.Body G (λ _ → R) w (λ _ → M.Driver R)
producer Γ (F.offer s k a m) = Offers.publish Γ (value Γ k) (value Γ a) m s
producer Γ (F.askP c p) = M.ask (wire Γ c) (producer (received Γ) p)
producer Γ (F.ifP b p q) = M.branch (M.to-flag (value Γ b)) (producer Γ p) (producer Γ q)

producer-exact : ∀ {G n} {w : G → Bool} (Γ : Stack G n) (p : F.Producer n) (g : G) →
  Lex.compile (M.run (producer {w = w} Γ p) g) ≡ meaningP p (env Γ g) (w g)
producer-exact Γ (F.offer s k a m) g = Offers.exact Γ (value Γ k) (value Γ a) m s g
producer-exact Γ (F.askP c p) g i = P.call (request c (env Γ g))
  (λ r → producer-exact {w = λ y → fst (request c (env Γ (fst y)))} (received Γ) p (g , r) i)
producer-exact Γ (F.ifP b p q) g with F.read b (env Γ g)
... | true = producer-exact Γ p g
... | false = producer-exact Γ q g

compile-exact : ∀ {G n} {w : G → Bool} (Γ : Stack G n) (p : F.Producer n) (g : G) →
  Lex.compile (M.run (M.dispatch (producer {w = w} Γ p)) g) ≡ dispatch-semantics p (env Γ g) (w g)
compile-exact Γ p g = M.dispatch-exact (producer Γ p) g ∙
  cong (λ u → P.bind u _) (producer-exact Γ p g)

-- A first-order program can be submitted at any finite lexical environment
-- with no imported values. Realize its de Bruijn slots as resident binders.
module Submission where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Nat.Base using (zero)

  Context : ℕ → Type
  Context zero = Unit
  Context (suc n) = Σ (Context n) (λ _ → Bool)

  variables : (n : ℕ) → Stack (Context n) n
  env (variables zero) _ ()
  lookup (variables zero) ()
  variables (suc n) = extend M.top (weaken (variables n))

  mount : (n : ℕ) → F.Env n → Context n
  mount zero γ = tt
  mount (suc n) γ = mount n (λ v → γ (F.there v)) , γ F.here

  private
    lookup-mount : ∀ n (γ : F.Env n) (v : F.Slot n) → env (variables n) (mount n γ) v ≡ γ v
    lookup-mount zero γ ()
    lookup-mount (suc n) γ F.here = refl
    lookup-mount (suc n) γ (F.there v) = lookup-mount n (λ j → γ (F.there j)) v

  source : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → Lex.Source Resident.Example.S M.Receipt w
  source {n} p γ w = M.run (M.dispatch (producer {w = λ _ → w} (variables n) p)) (mount n γ)

  exact : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) → Lex.compile (source p γ w) ≡ dispatch-semantics p γ w
  exact {n} p γ w = compile-exact {w = λ _ → w} (variables n) p (mount n γ) ∙
    cong (λ ρ → dispatch-semantics p ρ w) (funExt (lookup-mount n γ))
