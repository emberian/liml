{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentDeclaration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*; tt*; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
import PureLambdaSyntax as L
import InternalOperationCode as C
import InternalOperationResident as Resident
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import ScopedOperation as O
import ScopedOperationSource as Lex
open Resident.Example using (module M; module P; R; V)
private module B = Resident.Example

data Shape : Type where
  named ticket keyed-ticket : Shape
  product : Shape → Shape → Shape

arity : Shape → L.Ty
arity named = L.key
arity ticket = L.ticket
arity keyed-ticket = L.key L.⊗ L.ticket
arity (product x y) = arity x L.⊗ arity y

family : ∀ {Γ} (s : Shape) → C.Family L.Term Γ (arity s)
family named = C.name
family ticket = C.scalar
family keyed-ticket = C.sigma C.name (C.reply (L.var L.vz))
family (product x y) = C.sigma (family x) (family y)

data Fields : Shape → ℕ → Type where
  key-field : ∀ {n} → F.Expr n → Fields named n
  ticket-field : ∀ {n} → F.Expr n → Fields ticket n
  keyed-field : ∀ {n} → F.Expr n → F.Expr n → Fields keyed-ticket n
  pair-fields : ∀ {n x y} → Fields x n → Fields y n → Fields (product x y) n

payload : ∀ {n} (s : Shape) → Fields s n → F.Env n → M.D.Val (arity s)
payload named (key-field e) ρ = F.read e ρ
payload ticket (ticket-field e) ρ = F.read e ρ
payload keyed-ticket (keyed-field k t) ρ = F.read k ρ , F.read t ρ
payload (product s t) (pair-fields x y) ρ = payload s x ρ , payload t y ρ

-- A product extends the evaluation environment by the actual left field.
-- Both field values and their evidence retain the nesting of the declaration.
field-evidence : ∀ {Γ n} (s : Shape) (f : Fields s n) (ρ : F.Env n) (δ : M.D.Env Γ) →
  M.Decode.family (family s) δ (payload s f ρ)
field-evidence named (key-field e) ρ δ = tt*
field-evidence ticket (ticket-field e) ρ δ = tt*
field-evidence keyed-ticket (keyed-field k t) ρ δ = tt* , tt
field-evidence (product s t) (pair-fields x y) ρ δ =
  field-evidence s x ρ δ , field-evidence t y ρ (M.D.extend δ (payload s x ρ))

payload-value : ∀ {G n} (s : Shape) (f : Fields s n) (env : El.Stack G n) →
  V G (M.D.Val (arity s)) (λ g → payload s f (El.Stack.env env g))
payload-value named (key-field e) env = El.value env e
payload-value ticket (ticket-field e) env = El.value env e
payload-value keyed-ticket (keyed-field k t) env = B.both (El.value env k) (El.value env t)
payload-value (product s t) (pair-fields x y) env = B.both (payload-value s x env) (payload-value t y env)

private
  evidence-value : ∀ {G Γ n} (s : Shape) (f : Fields s n) (env : El.Stack G n)
    (δ : G → M.D.Env Γ) → M.Value G
    (λ g → M.Decode.family (family s) (δ g) (payload s f (El.Stack.env env g)))
    (λ g → field-evidence s f (El.Stack.env env g) (δ g))
  evidence-value named (key-field e) env δ = M.unit
  evidence-value ticket (ticket-field e) env δ = M.unit
  evidence-value keyed-ticket (keyed-field k t) env δ = M.pair M.unit (M.from-flag M.unit)
  evidence-value (product s t) (pair-fields x y) env δ =
    M.pair (evidence-value s x env δ)
      (evidence-value t y env (λ g → M.D.extend (δ g) (payload s x (El.Stack.env env g))))

field-value : ∀ {G Γ n} (s : Shape) (f : Fields s n) (env : El.Stack G n) (δ : G → M.D.Env Γ) →
  M.Value G (λ g → Σ (M.D.Val (arity s)) (M.Decode.family (family s) (δ g)))
    (λ g → payload s f (El.Stack.env env g) , field-evidence s f (El.Stack.env env g) (δ g))
field-value s f env δ = M.pair (payload-value s f env) (evidence-value s f env δ)

data Policy : Type where
  allow arrived badged : Policy
  follows : ℕ → Policy
  both either : Policy → Policy → Policy

data Proof : Policy → ℕ → Type where
  permit : ∀ {n} → Proof allow n
  arrival : ∀ {n} → Proof arrived n
  route : ∀ {k n} → Proof (follows k) n
  badge : ∀ {n} → F.Expr n → Proof badged n
  together : ∀ {l r n} → Proof l n → Proof r n → Proof (both l r) n
  take-left : ∀ {l r n} → Proof l n → Proof (either l r) n
  take-right : ∀ {l r n} → Proof r n → Proof (either l r) n

Capture = L.∅ L.▻ L.key
private
  LawContext : L.Ty → L.Ctx
  LawContext a = Capture L.▻ L.key L.▻ L.ticket L.▻ a L.▻ L.key

contract : ∀ {a} → Policy → C.Law L.Term B.E (LawContext a)
contract allow = C.allow
contract arrived = C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz)))))
contract (follows k) = C.follows k
contract badged = C.badge C.origin
contract (both l r) = C.both (contract l) (contract r)
contract (either l r) = C.either (contract l) (contract r)

code : Shape → Policy → C.OpCode B.E Capture
code s p = C.desc C.scalar (family s) (L.var (L.vs (L.vs (L.vs L.vz)))) (contract p)

descriptor : Shape → Policy → Bool → M.Descriptor
descriptor s p k = M.captured Capture (code s p) (M.D.extend M.empty-environment k)

descriptor-source : ∀ {G k} (s : Shape) (p : Policy) → V G Bool k → V G M.Descriptor (λ g → descriptor s p (k g))
descriptor-source s p k = M.capture
  (M.describe (M.form C.scalar) (M.form (family s)) (M.term (L.var (L.vs (L.vs (L.vs L.vz))))) (M.law (contract p)))
  (M.extend-env M.empty-env k)

argument : Bool → Bool × Unit* {ℓ-zero}
argument a = a , tt*

private
  inputs : Bool → Bool → Bool → M.D.Env (Capture L.▻ L.key L.▻ L.ticket)
  inputs cap call arg = M.D.extend (M.D.extend (M.D.extend M.empty-environment cap) call) arg

  output : ∀ {n} (s : Shape) (p : Policy) (f : Fields s n) (ρ : F.Env n) (cap call arg : Bool) →
    M.Op.Reply (descriptor s p cap) call (argument arg)
  output s p f ρ cap call arg = payload s f ρ , field-evidence s f ρ (inputs cap call arg)

-- The trace in this basis is an actual path. Following it supplies that path
-- together with the equality identifying its route with the observed one.
witness : ∀ {n} (s : Shape) (p : Policy) (f : Fields s n) (pr : Proof p n) (ρ : F.Env n)
  (cap call arg reached : Bool) (cutPath : cap ≡ reached) (arrivedPath : reached ≡ cap) →
  M.Op.Law (descriptor s p cap) call (argument arg) (output s p f ρ cap call arg) reached cutPath
witness s allow f permit ρ cap call arg reached cutPath arrivedPath = tt*
witness s arrived f arrival ρ cap call arg reached cutPath arrivedPath = arrivedPath
witness s (follows k) f route ρ cap call arg reached cutPath arrivedPath = cutPath , refl
witness s badged f (badge e) ρ cap call arg reached cutPath arrivedPath = lift (F.read e ρ)
witness s (both l r) f (together a b) ρ cap call arg reached cutPath arrivedPath =
  witness s l f a ρ cap call arg reached cutPath arrivedPath , witness s r f b ρ cap call arg reached cutPath arrivedPath
witness s (either l r) f (take-left a) ρ cap call arg reached cutPath arrivedPath =
  inl (witness s l f a ρ cap call arg reached cutPath arrivedPath)
witness s (either l r) f (take-right b) ρ cap call arg reached cutPath arrivedPath =
  inr (witness s r f b ρ cap call arg reached cutPath arrivedPath)

certify : ∀ {G n} (s : Shape) (p : Policy) (f : Fields s n) (pr : Proof p n) (env : El.Stack G n)
  {cap call arg reached : G → Bool} {q : ∀ g → cap g ≡ reached g} {r : ∀ g → reached g ≡ cap g} →
  M.Value G (λ g → cap g ≡ reached g) q → M.Value G (λ g → reached g ≡ cap g) r →
  M.Value G (λ g → M.Op.Law (descriptor s p (cap g)) (call g) (argument (arg g))
     (output s p f (El.Stack.env env g) (cap g) (call g) (arg g)) (reached g) (q g))
    (λ g → witness s p f pr (El.Stack.env env g) (cap g) (call g) (arg g) (reached g) (q g) (r g))
certify s allow f permit env q r = M.unit
certify s arrived f arrival env q r = r
certify s (follows k) f route env q r = M.pair q (M.same q)
certify s badged f (badge e) env q r = M.to-flag (El.value env e)
certify s (both l r) f (together a b) env {call = call} {arg} q back =
  M.pair (certify s l f a env {call = call} {arg} q back) (certify s r f b env {call = call} {arg} q back)
certify s (either l r) f (take-left a) env {call = call} {arg} q back =
  M.ambient (certify s l f a env {call = call} {arg} q back)
certify s (either l r) f (take-right b) env {call = call} {arg} q back =
  M.fresh (certify s r f b env {call = call} {arg} q back)

pack-reply : ∀ {n} (s : Shape) (p : Policy) (f : Fields s n) (pr : Proof p n) (ρ : F.Env n)
  (cap call arg reached : Bool) (q : cap ≡ reached) (r : reached ≡ cap) →
  O.atEnd (M.operation (descriptor s p cap)) call (argument arg) reached
pack-reply s p f pr ρ cap call arg reached q r =
  output s p f ρ cap call arg , q , witness s p f pr ρ cap call arg reached q r

response : ∀ {G n} (s : Shape) (p : Policy) (f : Fields s n) (pr : Proof p n) (env : El.Stack G n)
  {cap call arg reached : G → Bool} {q : ∀ g → cap g ≡ reached g} {r : ∀ g → reached g ≡ cap g} →
  M.Value G (λ g → cap g ≡ reached g) q → M.Value G (λ g → reached g ≡ cap g) r →
  M.Value G (λ g → O.atEnd (M.operation (descriptor s p (cap g))) (call g) (argument (arg g)) (reached g))
    (λ g → pack-reply s p f pr (El.Stack.env env g) (cap g) (call g) (arg g) (reached g) (q g) (r g))
response s p f pr env {cap} {call} {arg} q r =
  M.pair (field-value s f env (λ g → inputs (cap g) (call g) (arg g)))
    (M.pair q (certify s p f pr env {call = call} {arg} q r))

-- Fields and law witnesses see the captured variables, the actual call
-- world and argument, then the ticket and badge computed by the method.
record Declaration (n : ℕ) : Type where
  constructor declare
  field
    shape : Shape
    policy : Policy
    method : F.Method (suc (suc n))
    returns : Fields shape (suc (suc (suc (suc n))))
    certificate : Proof policy (suc (suc (suc (suc n))))
open Declaration

module Invoke {n} (d : Declaration n) (γ : F.Env n) (k call arg : Bool) where
  private
    module Old = El.Method F.scalar k call arg
    invocation = F.push arg (F.push call γ)

  publish : (z : Bool) → Old.Result z →
    O.atEnd (M.operation (descriptor (shape d) (policy d) k)) call (arg , tt*) z
  publish z ((t , _) , path , bit , back) =
    pack-reply (shape d) (policy d) (returns d) (certificate d)
      (F.push (lower bit) (F.push t invocation)) k call arg z path back

  meaning : P.Program (O.atEnd (M.operation (descriptor (shape d) (policy d) k)) call (arg , tt*)) call
  meaning = P.bind (Old.interpret (method d) invocation call) (λ z r → P.ret (publish z r))

driver-for : ∀ {n} (d : Declaration n) (γ : F.Env n) (k a w : Bool) → M.Driver R w
driver-for d γ k a w = M.driver (descriptor (shape d) (policy d) k)
  (λ call x → Invoke.meaning d γ k call (fst x)) (a , tt*)

module Offer {G n} (Γ : El.Stack G n) (d : Declaration n) {k a w : G → Bool}
  (key : V G Bool k) (input : V G Bool a) where
  private
    desc : G → M.Descriptor
    desc g = descriptor (shape d) (policy d) (k g)
    Inputs = M.MethodInputs desc
    current : Inputs → Bool
    current y = fst (snd y)
    actual : Inputs → Bool
    actual y = fst (snd (snd y))
    argument-value : V Inputs Bool actual
    argument-value = B.left (B.right M.top)

    stack : El.Stack Inputs (suc (suc n))
    stack = El.extend argument-value (El.extend (B.left M.top) (El.weaken Γ))
    underlying : M.Body Inputs (λ _ → R) current (λ y → El.Method.Result F.scalar (k (fst y)) (current y) (actual y))
    underlying = El.Methods.lower-method F.scalar {w = current} {x = current}
      stack (M.wk key) argument-value (method d)

    After : Type
    After = Σ[ y ∈ Inputs ] Σ[ z ∈ Bool ] El.Method.Result F.scalar (k (fst y)) (current y) (actual y) z
    end : After → Bool
    end r = fst (snd r)
    proof : (r : After) → El.Method.Result F.scalar (k (fst (fst r))) (current (fst r)) (actual (fst r)) (end r)
    proof r = snd (snd r)

    reported : (r : After) → O.atEnd (M.operation (desc (fst (fst r)))) (current (fst r)) (snd (snd (fst r))) (end r)
    reported r = Invoke.publish d (El.Stack.env Γ (fst (fst r))) (k (fst (fst r))) (current (fst r))
      (actual (fst r)) (end r) (proof r)

    -- The final method continuation sees its actual scalar return and both
    -- clock proofs, even when an intervening request changed its world.
    authored : M.Value After
      (λ r → O.atEnd (M.operation (desc (fst (fst r)))) (current (fst r)) (snd (snd (fst r))) (end r)) reported
    authored = response (shape d) (policy d) (returns d) (certificate d)
      (El.extend (M.from-flag (M.first (M.second (M.second original))))
        (El.extend (M.first (M.first original)) (El.weaken stack)))
      {cap = λ y → k (fst (fst y))} {call = λ y → current (fst y)} {arg = λ y → actual (fst y)} {reached = end}
      (M.first (M.second original)) (M.second (M.second (M.second original)))
      where
      original : M.Value After (λ y → El.Method.Result F.scalar (k (fst (fst y)))
        (current (fst y)) (actual (fst y)) (end y)) proof
      original = M.second {A = λ _ → Bool}
        {B = λ y z → El.Method.Result F.scalar (k (fst (fst y))) (current (fst y)) (actual (fst y)) z} M.top

    provider : M.Body Inputs (λ _ → R) current
      (λ y → O.atEnd (M.operation (desc (fst y))) (current y) (snd (snd y)))
    provider = M.consume underlying (M.yield authored)

    provider-exact : (y : Inputs) → Lex.compile (M.run provider y) ≡
      Invoke.meaning d (El.Stack.env Γ (fst y)) (k (fst y)) (current y) (actual y)
    provider-exact y = Lex.compile-bind (M.run underlying y) (λ z rr → Lex.pure (reported (y , z , rr))) ∙
      cong (λ t → P.bind t (λ z rr → P.ret (reported (y , z , rr))))
        (El.Methods.exact F.scalar {w = current} {x = current} stack (M.wk key) argument-value (method d) y)

  offer : M.Body G (λ _ → R) w (λ _ → M.Driver R)
  offer = M.offer (descriptor-source (shape d) (policy d) key) provider (B.both input M.unit)

  exact : (g : G) → Lex.compile (M.run offer g) ≡ P.ret (driver-for d (El.Stack.env Γ g) (k g) (a g) (w g))
  exact g = cong (λ m → P.ret {A = M.Driver R} (M.driver {R = R} {w = w g} (desc g) m (a g , tt*)))
    (funExt λ z → funExt λ v → provider-exact (g , z , v))

-- A source may retain any previously authored producer, construct a new
-- declaration, or wait for further answers before choosing what to publish.
data Producer (n : ℕ) : Type where
  existing : F.Producer n → Producer n
  offer : Declaration n → F.Expr n → F.Expr n → Producer n
  ask : F.Wire n → Producer (suc (suc n)) → Producer n
  branch : F.Expr n → Producer n → Producer n → Producer n

meaning : ∀ {n} → Producer n → F.Env n → (w : Bool) → P.Program (M.Driver R) w
meaning (existing p) γ w = El.meaningP p γ w
meaning (offer d k a) γ w = P.ret (driver-for d γ (F.read k γ) (F.read a γ) w)
meaning (ask c p) γ w = P.call (El.request c γ) (λ r → meaning p (El.post γ r) (fst (El.request c γ)))
meaning (branch b p q) γ w with F.read b γ
... | true = meaning p γ w
... | false = meaning q γ w

elaborate : ∀ {G n} {w : G → Bool} (Γ : El.Stack G n) → Producer n → M.Body G (λ _ → R) w (λ _ → M.Driver R)
elaborate Γ (existing p) = El.producer Γ p
elaborate Γ (offer d k a) = Offer.offer Γ d (El.value Γ k) (El.value Γ a)
elaborate Γ (ask c p) = M.ask (El.wire Γ c) (elaborate (El.received Γ) p)
elaborate Γ (branch b p q) = M.branch (M.to-flag (El.value Γ b)) (elaborate Γ p) (elaborate Γ q)

elaborate-exact : ∀ {G n} {w : G → Bool} (Γ : El.Stack G n) (p : Producer n) (g : G) →
  Lex.compile (M.run (elaborate {w = w} Γ p) g) ≡ meaning p (El.Stack.env Γ g) (w g)
elaborate-exact {w = w} Γ (existing p) g = El.producer-exact {w = w} Γ p g
elaborate-exact {w = w} Γ (offer d k a) g = Offer.exact Γ d {w = w} (El.value Γ k) (El.value Γ a) g
elaborate-exact Γ (ask c p) g i = P.call (El.request c (El.Stack.env Γ g))
  (λ r → elaborate-exact {w = λ y → fst (El.request c (El.Stack.env Γ (fst y)))} (El.received Γ) p (g , r) i)
elaborate-exact Γ (branch b p q) g with F.read b (El.Stack.env Γ g)
... | true = elaborate-exact Γ p g
... | false = elaborate-exact Γ q g

dispatch : ∀ {n} → Producer n → F.Env n → (w : Bool) → P.Program M.Receipt w
dispatch p γ w = P.bind (meaning p γ w) λ z d →
  P.bind (M.Driver.method d z (M.Driver.argument d)) (λ end rr → P.ret (M.Driver.descriptor d , z , M.Driver.argument d , rr))

dispatch-exact : ∀ {G n} {w : G → Bool} (Γ : El.Stack G n) (p : Producer n) (g : G) →
  Lex.compile (M.run (M.dispatch (elaborate {w = w} Γ p)) g) ≡ dispatch p (El.Stack.env Γ g) (w g)
dispatch-exact Γ p g = M.dispatch-exact (elaborate Γ p) g ∙ cong (λ t → P.bind t _) (elaborate-exact Γ p g)

-- The previous scalar ABI is an instance of the grammar, including the
-- badge witness and the reverse arrival path supplied by the original run.
scalar : ∀ {n} → F.Method (suc (suc n)) → Declaration n
scalar m = declare ticket (both badged arrived) m (ticket-field (F.ref (F.there F.here)))
  (together (badge (F.ref F.here)) arrival)

scalar-code : code ticket (both badged arrived) ≡ Resident.Example.spec false
scalar-code = refl

scalar-driver : ∀ {n} (γ : F.Env n) (k a w : Bool) (m : F.Method (suc (suc n))) →
  driver-for (scalar m) γ k a w ≡ El.driver F.scalar γ k a m w
scalar-driver γ k a w m = cong (λ method → M.driver {R = R} {w = w} (descriptor ticket (both badged arrived) k) method (a , tt*))
  (funExt λ z → funExt λ x → P.bind-unit (El.Method.interpret F.scalar k z (fst x) m (F.push (fst x) (F.push z γ)) z))

-- Product depth is observable in the actual operation code. Any depth can
-- be offered after a prior request, with independent field reads and laws.
spine : ℕ → Shape
spine zero = ticket
spine (suc n) = product named (spine n)

private
  depth : L.Ty → ℕ
  depth (s L.⊗ t) = suc (depth t)
  depth _ = zero

unbounded : ∀ n p → depth (C.Shape.output (code (spine n) p)) ≡ n
unbounded zero p = refl
unbounded (suc n) p = cong suc (unbounded n p)

module Width (n : ℕ) where
  private
    row : ∀ {q} (size : ℕ) → F.Expr q → F.Expr q → Fields (spine size) q
    row zero k t = ticket-field t
    row (suc size) k t = pair-fields (key-field k) (row size k t)

    build : ∀ {q} (size : ℕ) (m : F.Method (suc (suc q))) → Declaration q
    build size m = declare (spine size) (both (follows zero) badged) m
      (row size (F.ref (F.there (F.there F.here))) (F.ref (F.there F.here)))
      (together route (badge (F.ref F.here)))

  select-width : ∀ {q} (c : F.Wire q) (m : F.Method (suc (suc (suc (suc q))))) → Producer q
  select-width c m = ask c (branch (F.ref F.here)
    (offer (build (suc n) m) (F.ref (F.there F.here)) (F.ref (F.there F.here)))
    (offer (build n m) (F.ref (F.there F.here)) (F.ref (F.there F.here))))

  ingress : (w : Bool) → P.Program (M.Driver R) w
  ingress w = meaning (select-width {q = zero} (F.wire (F.lit false) (F.lit false) (F.lit false))
    (F.deliver (F.ref F.here) (F.ref (F.there F.here)) (F.ref F.here))) (λ ()) w

  -- A run chooses the successor width from the actual ingress reply. Read
  -- that width from the first-class driver it publishes, before any call.
  private
    ingress-play : ∀ w → Bool → Bool → P.Play (ingress w)
    ingress-play w t true = (t , lift true) , tt*
    ingress-play w t false = (t , lift false) , tt*

  selected-depth : (w t mode : Bool) →
    depth (C.Shape.output (M.Descriptor.code (M.Driver.descriptor
      (P.value (ingress w) (ingress-play w t mode))))) ≡ F.choose mode (suc n) n
  selected-depth w t true = unbounded (suc n) (both (follows zero) badged)
  selected-depth w t false = unbounded n (both (follows zero) badged)

module Closed where
  open import Cubical.Data.Unit.Base using (tt)
  source : Producer zero → (w : Bool) → Lex.Source Resident.Example.S M.Receipt w
  source p w = M.run (M.dispatch (elaborate {w = λ _ → w} (El.Submission.variables zero) p)) tt

  exact : (p : Producer zero) (w : Bool) → Lex.compile (source p w) ≡ dispatch p (λ ()) w
  exact p w = dispatch-exact {w = λ _ → w} (El.Submission.variables zero) p tt ∙
    cong (λ γ → dispatch p γ w) (funExt (λ ()))

-- Row expressions can choose either component of a product independently at
-- publication time. Their fields still read data later, at the actual return.
ReturnRow : ℕ → Type
ReturnRow n = Σ[ s ∈ Shape ] Fields s (suc (suc (suc (suc n))))

data RowExpr (n : ℕ) : Type where
  field-row : ∀ {s} → Fields s (suc (suc (suc (suc n)))) → RowExpr n
  join-row : RowExpr n → RowExpr n → RowExpr n
  if-row : F.Expr n → RowExpr n → RowExpr n → RowExpr n

private
  join : ∀ {n} → ReturnRow n → ReturnRow n → ReturnRow n
  join (s , xs) (t , ys) = product s t , pair-fields xs ys

read-row : ∀ {n} → RowExpr n → F.Env n → ReturnRow n
read-row (field-row {s} f) γ = s , f
read-row (join-row l r) γ = join (read-row l γ) (read-row r γ)
read-row (if-row b l r) γ = F.choose (F.read b γ) (read-row l γ) (read-row r γ)

private
  -- Compilation distributes finite decisions underneath product formation.
  -- Only the selected leaves contribute fields to the resulting descriptor.
  assemble : ∀ {n} → RowExpr n → (ReturnRow n → Producer n) → Producer n
  assemble (field-row {s} f) k = k (s , f)
  assemble (join-row l r) k = assemble l (λ x → assemble r (λ y → k (join x y)))
  assemble (if-row b l r) k = branch b (assemble l k) (assemble r k)

  assemble-exact : ∀ {n} (r : RowExpr n) (k : ReturnRow n → Producer n) (γ : F.Env n) (w : Bool) →
    meaning (assemble r k) γ w ≡ meaning (k (read-row r γ)) γ w
  assemble-exact (field-row f) k γ w = refl
  assemble-exact (join-row l r) k γ w =
    assemble-exact l (λ x → assemble r (λ y → k (join x y))) γ w ∙
    assemble-exact r (λ y → k (join (read-row l γ) y)) γ w
  assemble-exact (if-row b l r) k γ w with F.read b γ
  ... | true = assemble-exact l k γ w
  ... | false = assemble-exact r k γ w

module PublishRow {n} (r : RowExpr n) (p : Policy) (m : F.Method (suc (suc n)))
  (proof : Proof p (suc (suc (suc (suc n))))) (key input : F.Expr n) where
  private
    install : ReturnRow n → Declaration n
    install (s , f) = declare s p m f proof
  source : Producer n
  source = assemble r (λ f → offer (install f) key input)

  exact : (γ : F.Env n) (w : Bool) → meaning source γ w ≡
    P.ret (driver-for (install (read-row r γ)) γ (F.read key γ) (F.read input γ) w)
  exact = assemble-exact r (λ f → offer (install f) key input)
