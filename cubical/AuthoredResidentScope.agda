{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentScope where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as A
import AuthoredResidentRegrading as Grade

import InternalOperationResident as Resident
import ScopedOperation as O
import ScopedOperationSource as Lex
import ResidentProtocol as RP
open Resident.Example using (module M; R; Wire)
module Row = M.Row
module Ops = Row.Row

data Phase : Type where client provider : Phase

-- Operation addresses and Boolean variables have independent scopes. A
-- provider can use earlier operations and its own captured values. Its
-- clients can call it repeatedly, including from another local provider.
data Exit : Phase → ℕ → Type where
  report : ∀ {n} → F.Expr n → F.Expr n → Exit client n
  deliver : ∀ {n} → F.Method n → Exit provider n

data Block (p : Phase) (k n : ℕ) : Type where
  end : Exit p n → Block p k n
  ask : F.Wire n → Block p k (suc (suc n)) → Block p k n
  perform : F.Slot k → F.Expr n → Block p k (suc (suc n)) → Block p k n
  ifB : F.Expr n → Block p k n → Block p k n → Block p k n
  local : F.Mode → F.Expr n → Block provider k (suc (suc n)) → Block p (suc k) n → Block p k n

pattern answer x y = end (report x y)
pattern method m = end (deliver m)

sub : ∀ {p k n m} → F.Subst n m → Block p k n → Block p k m
sub σ (answer x y) = answer (F.splice σ x) (F.splice σ y)
sub σ (method m) = method (F.method-sub σ m)
sub σ (ask c t) = ask (F.wire-sub σ c) (sub (F.lift₂ σ) t)
sub σ (perform op a t) = perform op (F.splice σ a) (sub (F.lift₂ σ) t)
sub σ (ifB e t f) = ifB (F.splice σ e) (sub σ t) (sub σ f)
sub σ (local s key m t) = local s (F.splice σ key) (sub (F.lift₂ σ) m) (sub σ t)

op : F.Mode → Bool → O.Operation Bool
op s key = M.operation (A.descriptor s key)

data Scope : ℕ → Type where
  root : Scope zero
  extend : ∀ {k} → Scope k → F.Mode → Bool → Scope (suc k)

row : ∀ {k} → Scope k → Row.Row
row root = R
row (extend γ s key) = Row.ext (row γ) (op s key)

data Result : Phase → Type where
  pair : Result client
  receipt : (s : F.Mode) (capture call arg : Bool) → Result provider

Output : ∀ {p} → Result p → Bool → Type
Output pair _ = Bool × Bool
Output (receipt s key w arg) = A.Method.Result s key w arg

-- Erasure at this observer is explicit. The continuation still runs at the
-- successor of the full typed reply. A scalar exposes its law's badge; a
-- packet exposes its certified returned key. Both expose their ticket.
Fields = Bool × Bool

observe : ∀ s key w a → O.View (op s key) w (A.argument s key w a) → Fields
observe F.scalar key w a (z , (t , _) , path , badge , proof) = lower badge , t
observe F.packet key w a (z , ((returned , t) , _) , path , proof) = returned , t

record Request (T : Row.Row) (w : Bool) : Type where
  constructor request
  field
    command : Ops.Cmd T w
    fields : Ops.Ans T w command → Fields
open Request

inherit : ∀ {T w} (o : O.Operation Bool) → Request T w → Request (Row.ext T o) w
inherit o (request c h) = request (inl c) h

physical : ∀ {k} (γ : Scope k) (w : Bool) → Wire → Request (row γ) w
physical root w c = request c (λ r → lower (snd r) , fst r)
physical (extend γ s d) w c = inherit (op s d) (physical γ w c)

lookup : ∀ {k} (γ : Scope k) → F.Slot k → (w a : Bool) → Request (row γ) w
lookup (extend γ s d) F.here w a = request (inr (A.argument s d w a)) (observe s d w a)
lookup (extend γ s d) (F.there v) w a = inherit (op s d) (lookup γ v w a)

push₂ : ∀ {n} → Fields → F.Env n → F.Env (suc (suc n))
push₂ (h , t) γ = F.push h (F.push t γ)

-- At a method terminator, run the same intrinsically typed resident body
-- used by the first-order producer. The lexical environment supplies the
-- constants at this cut, while later physical answers remain open.
constants : ∀ {n} → F.Env n → A.Stack Unit n
A.Stack.env (constants ρ) _ = ρ
A.Stack.lookup (constants ρ) v = M.key (ρ v)

terminal : ∀ {n} (s : F.Mode) (key w a : Bool) → F.Method n → F.Env n →
  (z : Bool) → Lex.Source (Row.sig R) (Output (receipt s key w a)) z
terminal s key w a m ρ z = M.run
  (A.Methods.lower-method s {w = λ _ → w} {x = λ _ → z} (constants ρ) (M.key key) (M.key a) m) tt

terminal-exact : ∀ {n} s key w a (m : F.Method n) ρ z →
  Lex.compile (terminal s key w a m ρ z) ≡ A.Method.interpret s key w a m ρ z
terminal-exact s key w a m ρ z = A.Methods.exact s {w = λ _ → w} {x = λ _ → z}
  (constants ρ) (M.key key) (M.key a) m tt

bring : ∀ {k X w} (γ : Scope k) → Lex.Source (Row.sig R) X w → Lex.Source (Row.sig (row γ)) X w
bring root t = t
bring (extend γ s d) t = Lex.weaken (op s d) (bring γ t)

bringP : ∀ {k} {X : Bool → Type} {w} (γ : Scope k) →
  Row.P.Program R X w → Row.P.Program (row γ) X w
bringP root t = t
bringP (extend γ s d) t = O.One.weaken (Row.sig (row γ)) (op s d) (bringP γ t)

bring-exact : ∀ {k X w} (γ : Scope k) (t : Lex.Source (Row.sig R) X w) →
  Lex.compile (bring γ t) ≡ bringP γ (Lex.compile t)
bring-exact root t = refl
bring-exact (extend γ s d) t = Lex.CompileWeaken.compile-weaken (Row.sig (row γ)) (op s d) (bring γ t)
  ∙ cong (O.One.weaken (Row.sig (row γ)) (op s d)) (bring-exact γ t)

-- The phase fixes the terminal family, including a provider's *actual*
-- invocation. Only the local client gets a fresh operation address.
module Fold {ℓ} (Tree : Row.Row → (Bool → Type) → Bool → Type ℓ)
  (ret : ∀ {T X w} → X w → Tree T X w)
  (call : ∀ {T X w} (c : Ops.Cmd T w) →
    ((r : Ops.Ans T w c) → Tree T X (Ops.dest T w c r)) → Tree T X w)
  (install : ∀ {T X w} (o : O.Operation Bool) →
    ((u : Bool) (a : O.Operation.Arg o u) → Tree T (O.atEnd o u a) u) →
    Tree (Row.ext T o) X w → Tree T X w)
  (finish : ∀ {k n} (γ : Scope k) s key w a (m : F.Method n) ρ z →
    Tree (row γ) (Output (receipt s key w a)) z) where

  run : ∀ {p k n} (γ : Scope k) (r : Result p) → Block p k n → F.Env n →
    (w : Bool) → Tree (row γ) (Output r) w
  run γ r (ask c t) ρ w = call (command q) (λ x → run γ r t (push₂ (fields q x) ρ) _)
    where q = physical γ w (A.request c ρ)
  run γ r (perform name a t) ρ w = call (command q) (λ x → run γ r t (push₂ (fields q x) ρ) _)
    where q = lookup γ name w (F.read a ρ)
  run γ r (ifB e t f) ρ w = F.choose (F.read e ρ) (run γ r t ρ w) (run γ r f ρ w)
  run γ r (local F.scalar e m t) ρ w = install (op F.scalar d)
    (λ u a → run γ (receipt F.scalar d u (fst a)) m (push₂ (fst a , u) ρ) u)
    (run (extend γ F.scalar d) r t ρ w)
    where d = F.read e ρ
  run γ r (local F.packet e m t) ρ w = install (op F.packet d)
    (λ u a → run γ (receipt F.packet d u (fst a)) m (push₂ (fst a , u) ρ) u)
    (run (extend γ F.packet d) r t ρ w)
    where d = F.read e ρ
  run γ pair (answer x y) ρ w = ret (F.read x ρ , F.read y ρ)
  run γ (receipt s key u a) (method m) ρ w = finish γ s key u a m ρ w

module Written = Fold (λ T → Lex.Source (Row.sig T)) Lex.pure Lex.ask Lex.declare
  (λ γ s d w a m ρ z → bring γ (terminal s d w a m ρ z))

module Machine = Fold (λ T X → Row.P.Program T X) RP.Protocol.ret RP.Protocol.call
  (λ {T} o m t → O.One.close (Row.sig T) o m t)
  (λ γ s d w a m ρ z → bringP γ (A.Method.interpret s d w a m ρ z))

exact : ∀ {p k n} (γ : Scope k) (r : Result p) (b : Block p k n) ρ w →
  Lex.compile (Written.run γ r b ρ w) ≡ Machine.run γ r b ρ w
exact γ pair (answer x y) ρ w = refl
exact γ (receipt s d u a) (method m) ρ w =
  bring-exact γ (terminal s d u a m ρ w) ∙ cong (bringP γ) (terminal-exact s d u a m ρ w)
exact γ r (ask c t) ρ w i = RP.Protocol.call (command q)
  (λ x → exact γ r t (push₂ (fields q x) ρ) _ i)
  where q = physical γ w (A.request c ρ)
exact γ r (perform name a t) ρ w i = RP.Protocol.call (command q)
  (λ x → exact γ r t (push₂ (fields q x) ρ) _ i)
  where q = lookup γ name w (F.read a ρ)
exact γ r (ifB e t f) ρ w with F.read e ρ
... | true = exact γ r t ρ w
... | false = exact γ r f ρ w
exact γ r (local F.scalar e m t) ρ w i = O.One.close (Row.sig (row γ)) (op F.scalar d)
  (λ u a → exact γ (receipt F.scalar d u (fst a)) m (push₂ (fst a , u) ρ) u i)
  (exact (extend γ F.scalar d) r t ρ w i)
  where d = F.read e ρ
exact γ r (local F.packet e m t) ρ w i = O.One.close (Row.sig (row γ)) (op F.packet d)
  (λ u a → exact γ (receipt F.packet d u (fst a)) m (push₂ (fst a , u) ρ) u i)
  (exact (extend γ F.packet d) r t ρ w i)
  where d = F.read e ρ

-- Composition is valid for any typed continuation over the reached cut,
-- including one which immediately makes further calls on the same row.
compose : ∀ {p k n X} (γ : Scope k) (r : Result p) (b : Block p k n) ρ w
  (h : (z : Bool) → Output r z → Lex.Source (Row.sig (row γ)) X z) →
  Lex.compile (Lex.bind (Written.run γ r b ρ w) h) ≡
  Row.P.bind (row γ) (Machine.run γ r b ρ w) (λ z v → Lex.compile (h z v))
compose γ r b ρ w h = Lex.compile-bind (Written.run γ r b ρ w) h ∙
  cong (λ t → Row.P.bind (row γ) t (λ z v → Lex.compile (h z v))) (exact γ r b ρ w)

-- Lifting a substitution at an operation return preserves both coordinates
-- whichever public shape its descriptor selected.
under : ∀ {n m} (σ : F.Subst n m) h (ρ : F.Env m) →
  F.pull (F.lift₂ σ) (push₂ h ρ) ≡ push₂ h (F.pull σ ρ)
under σ (b , t) ρ = F.read-lift₂ σ b t ρ

private
  step : ∀ {T w} {X : Bool → Type} (q : Request T w) →
    ((h : Fields) (z : Bool) → Row.P.Program T X z) → Row.P.Program T X w
  step q f = RP.Protocol.call (command q) (λ x → f (fields q x) _)

  install-at : ∀ {p k n} (γ : Scope k) (r : Result p) (s : F.Mode) (d : Bool)
    (m : Block provider k (suc (suc n))) (t : Block p (suc k) n) (ρ : F.Env n) (w : Bool) → Row.P.Program (row γ) (Output r) w
  install-at γ r F.scalar d m t ρ w = O.One.close (Row.sig (row γ)) (op F.scalar d)
    (λ u a → Machine.run γ (receipt F.scalar d u (fst a)) m (push₂ (fst a , u) ρ) u)
    (Machine.run (extend γ F.scalar d) r t ρ w)
  install-at γ r F.packet d m t ρ w = O.One.close (Row.sig (row γ)) (op F.packet d)
    (λ u a → Machine.run γ (receipt F.packet d u (fst a)) m (push₂ (fst a , u) ρ) u)
    (Machine.run (extend γ F.packet d) r t ρ w)

-- Each branch is quantified over the actual future answer (and each
-- installed method over its future caller). The result is equality of the
-- whole open computation, so intermediate requests remain observable.
splice : ∀ {p k n m} (γ : Scope k) (r : Result p) (σ : F.Subst n m) (b : Block p k n) ρ w →
  Machine.run γ r (sub σ b) ρ w ≡ Machine.run γ r b (F.pull σ ρ) w
splice γ pair σ (answer x y) ρ w i = RP.Protocol.ret (F.read-splice σ x ρ i , F.read-splice σ y ρ i)
splice γ (receipt s d u a) σ (method m) ρ w =
  cong (bringP γ) (Grade.Methods.splice s d u a σ m ρ w)
splice γ r σ (ask c t) ρ w =
  (λ i → step q (λ h z → (splice γ r (F.lift₂ σ) t (push₂ h ρ) z ∙
    cong (λ δ → Machine.run γ r t δ z) (under σ h ρ)) i)) ∙
  cong (λ c → step (physical γ w c) (λ h z → Machine.run γ r t (push₂ h (F.pull σ ρ)) z)) (Grade.wire-splice σ c ρ)
  where q = physical γ w (A.request (F.wire-sub σ c) ρ)
splice γ r σ (perform name a t) ρ w =
  (λ i → step q (λ h z → (splice γ r (F.lift₂ σ) t (push₂ h ρ) z ∙
    cong (λ δ → Machine.run γ r t δ z) (under σ h ρ)) i)) ∙
  cong (λ v → step (lookup γ name w v) (λ h z → Machine.run γ r t (push₂ h (F.pull σ ρ)) z)) (F.read-splice σ a ρ)
  where q = lookup γ name w (F.read (F.splice σ a) ρ)
splice γ r σ (ifB e t f) ρ w i =
  F.choose (F.read-splice σ e ρ i) (splice γ r σ t ρ w i) (splice γ r σ f ρ w i)
splice γ r σ (local F.scalar e m t) ρ w =
  (λ i → O.One.close (Row.sig (row γ)) (op F.scalar d)
    (λ u x → (splice γ (receipt F.scalar d u (fst x)) (F.lift₂ σ) m (push₂ (fst x , u) ρ) u ∙
      cong (λ δ → Machine.run γ (receipt F.scalar d u (fst x)) m δ u) (under σ (fst x , u) ρ)) i)
    (splice (extend γ F.scalar d) r σ t ρ w i)) ∙
  cong (λ v → install-at γ r F.scalar v m t (F.pull σ ρ) w) (F.read-splice σ e ρ)
  where d = F.read (F.splice σ e) ρ
splice γ r σ (local F.packet e m t) ρ w =
  (λ i → O.One.close (Row.sig (row γ)) (op F.packet d)
    (λ u x → (splice γ (receipt F.packet d u (fst x)) (F.lift₂ σ) m (push₂ (fst x , u) ρ) u ∙
      cong (λ δ → Machine.run γ (receipt F.packet d u (fst x)) m δ u) (under σ (fst x , u) ρ)) i)
    (splice (extend γ F.packet d) r σ t ρ w i)) ∙
  cong (λ v → install-at γ r F.packet v m t (F.pull σ ρ) w) (F.read-splice σ e ρ)
  where d = F.read (F.splice σ e) ρ

compile-splice : ∀ {p k n m} (γ : Scope k) (r : Result p) (σ : F.Subst n m) (b : Block p k n) ρ w →
  Lex.compile (Written.run γ r (sub σ b) ρ w) ≡ Lex.compile (Written.run γ r b (F.pull σ ρ) w)
compile-splice γ r σ b ρ w = exact γ r (sub σ b) ρ w ∙ splice γ r σ b ρ w ∙ sym (exact γ r b (F.pull σ ρ) w)
