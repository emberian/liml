{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicSourceBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoToEquiv; isContr→Iso)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
import PureLambdaNormal as L
import DependentIntrinsicVariable
import DependentInterfaceNormalization

OK : Bool → Type
OK false = Unit
OK true = ⊥

ok-prop : ∀ k → isProp (OK k)
ok-prop false _ _ = refl
ok-prop true ()

module V = DependentIntrinsicVariable.Model Bool Unit (λ k _ → OK k)
module S = V.S
module I = S.I
module D = I.D
private module N = DependentInterfaceNormalization.Model Bool Unit

empty-env : D.Env L.∅
empty-env = DependentIntrinsicVariable.Pinned.empty-env

ground : I.Context L.∅
ground = I.context Unit (λ _ → empty-env)

all-keys = I.extend ground (S.Name ground)
pinned = DependentIntrinsicVariable.Pinned.pinned

-- A closed argument inhabitant for every ambient cut: given a key and its
-- ticket, return that ticket with the supplied witness.
module Identity {Γ} (Ω : I.Context Γ) where
  name = S.Name Ω
  extended = I.extend Ω name
  answer = S.Reply extended (I.newest {Ω = Ω} name)
  formed : S.Form extended answer
  formed = S.reply (S.top {Ω = Ω} S.name)

  under = I.extend extended answer
  result = I.weaken {Ω = extended} {A = answer} answer
  fun = I.Pi {Ω = extended} answer result
  A = I.Pi {Ω = Ω} name fun

  declared : S.Form Ω A
  declared = S.pi S.name (S.pi formed (S.weaken-form formed formed))

  inhabitant = I.bind {Ω = Ω} {A = name} {B = fun}
    (I.bind {Ω = extended} {A = answer} {B = result} (I.newest {Ω = extended} answer))
  authored : S.Expr Ω A inhabitant
  authored = S.lam S.name (S.lam formed (S.top formed))

module Old = Identity all-keys
module Here = Identity pinned

-- In the alternative telescope every returned ticket must satisfy the *outer*
-- key. Instantiating the method at false gives a witness that the outer key
-- permits a ticket. The presence of this binder forces the outer key to false.
outer-reply = S.Reply all-keys (I.newest {Ω = ground} (S.Name ground))
outer-form : S.Form all-keys outer-reply
outer-form = S.reply (S.top {Ω = ground} S.name)

guarded-result = I.weaken {Ω = Old.extended} {A = Old.answer}
  (I.weaken {Ω = all-keys} {A = Old.name} outer-reply)
guarded-fun = I.Pi {Ω = Old.extended} Old.answer guarded-result
guard = I.Pi {Ω = all-keys} Old.name guarded-fun

guard-form : S.Form all-keys guard
guard-form = S.pi S.name (S.pi Old.formed
  (S.weaken-form (S.weaken-form outer-form S.name) Old.formed))

guarded = I.extend all-keys guard
local = I.extend pinned Here.A

default-method : D.Val (L.key L.⇒ L.ticket L.⇒ L.ticket)
default-method _ r = r

guarded-center : I.World guarded
guarded-center = (tt , false , tt*) , default-method , λ _ _ _ _ → tt

guarded-contr : isContr (I.World guarded)
fst guarded-contr = guarded-center
snd guarded-contr ((tt , false , tt*) , f , h) = refl
snd guarded-contr ((tt , true , tt*) , f , h) = Empty.rec (h false tt* tt tt)

local-center : I.World local
local-center = tt , default-method , λ _ _ _ h → h

local-contr : isContr (I.World local)
fst local-contr = local-center
snd local-contr (tt , f , h) i = tt , f , λ k hx t hr → ok-prop k hr (h k hx t hr) i

both-pinned : (g : I.World guarded) → Path (D.Env _) (I.env guarded g) (I.env local local-center)
both-pinned ((tt , false , tt*) , f , h) = refl
both-pinned ((tt , true , tt*) , f , h) = Empty.rec (h false tt* tt tt)

-- The two extended semantic contexts are equal over the actual arity
-- environment. Their displayed prefixes differ on the key true.
same-extended : guarded ≡ local
same-extended = align ∙ change
  where
  align : guarded ≡ I.context (I.World guarded) (λ _ → I.env local local-center)
  align i = I.context (I.World guarded) (λ g → both-pinned g i)
  change : I.context (I.World guarded) (λ _ → I.env local local-center) ≡ local
  change i = I.context (ua (isoToEquiv (isContr→Iso guarded-contr local-contr)) i)
    (λ _ → I.env local local-center)

-- Context is an Agda index of Expr. Ordinary transport along the previous
-- path therefore supplies an intrinsic body that accesses the older key.
slot : (Ω : I.Context ((L.∅ L.▻ L.key) L.▻ (L.key L.⇒ L.ticket L.⇒ L.ticket))) → I.Typed {Ω = Ω} (S.Name Ω)
slot Ω = L.var (L.vs L.vz) , λ _ → tt*

guarded-body : S.Expr guarded (S.Name guarded) (slot guarded)
guarded-body = S.wk {Ω = all-keys} {A = S.Name all-keys} {B = guard}
  guard-form (S.top {Ω = ground} S.name)

body : S.Expr local (S.Name local) (slot local)
body = subst (λ Ω → S.Expr Ω (S.Name Ω) (slot Ω)) same-extended guarded-body

family = I.Pi {Ω = pinned} Here.A (S.Name local)
method = I.bind {Ω = pinned} {A = Here.A} {B = S.Name local} (slot local)
source = I.call {Ω = pinned} {A = Here.A} {B = S.Name local} method Here.inhabitant

source-expr : S.Expr pinned (S.Name pinned) source
source-expr = S.app {Ω = pinned} {A = Here.A} {B = S.Name local} S.name
  (S.lam Here.declared body) Here.authored

module Out = N.At pinned (S.Name pinned)

readback-head : fst (Out.normalize source) ≡ L.atomK (L.head L.vz)
readback-head = refl

no-intrinsic-readback : S.Expr pinned (S.Name pinned) (Out.emit (Out.normalize source)) → ⊥
no-intrinsic-readback e = false≢true (snd (V.intrinsic-scope e tt true))

