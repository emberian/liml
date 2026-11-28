{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGroundMap where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.HLevels using (isSetRetract; isSetΣSndProp; isSet×; isSetΠ; isPropΠ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Discrete→isSet)
open import PureLambdaDiscrete using (varDiscrete)
open import GenerativeRenamingCriterion using (var-injective)
import PureLambdaSyntax as L
import PureLambdaStructure as S
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Scope
import GenerativeRequestSource as Source
import GenerativeRequestSubstitution as Request
import GenerativeGroundOwnership as O
import GenerativeGroundSelectors as Q

private variable
  Γ Δ Θ : L.Ctx
  α β χ : O.Layout Γ

record Map {Γ Δ} (α : O.Layout Γ) (β : O.Layout Δ) : Type where
  constructor mapping
  field
    keys : L.Var Γ L.key → L.Var Δ L.key
    tickets : L.Var Γ L.ticket → L.Var Δ L.ticket
    owns : (v : L.Var Γ L.ticket) → O.owner β (tickets v) ≡ keys (O.owner α v)
open Map public

map-path : {f g : Map α β} → (∀ v → keys f v ≡ keys g v) →
  (∀ v → tickets f v ≡ tickets g v) → f ≡ g
keys (map-path p q i) v = p v i
tickets (map-path p q i) v = q v i
owns (map-path {α = α} {β = β} {f = f} {g = g} p q i) v = isProp→PathP
  (λ j → Discrete→isSet varDiscrete (O.owner β (q v j)) (p (O.owner α v) j))
  (owns f v) (owns g v) i

map-set : {α : O.Layout Γ} {β : O.Layout Δ} → isSet (Map α β)
map-set {Γ} {Δ} {α} {β} = isSetRetract pack unpack (λ f → refl)
  (isSetΣSndProp (isSet× (isSetΠ (λ _ → var-set)) (isSetΠ (λ _ → var-set)))
                 (λ z → isPropΠ (λ _ → var-set _ _)))
  where
  var-set : ∀ {a} → isSet (L.Var Δ a)
  var-set = Discrete→isSet varDiscrete
  Fields = (L.Var Γ L.key → L.Var Δ L.key) × (L.Var Γ L.ticket → L.Var Δ L.ticket)
  Rule : Fields → Type
  Rule z = (v : L.Var Γ L.ticket) → O.owner β (snd z v) ≡ fst z (O.owner α v)
  pack : Map α β → Σ Fields Rule
  pack f = (keys f , tickets f) , owns f
  unpack : Σ Fields Rule → Map α β
  unpack ((k , t) , p) = mapping k t p

identity : (α : O.Layout Γ) → Map α α
identity α = mapping (λ v → v) (λ v → v) (λ v → refl)

then : Map α β → Map β χ → Map α χ
then f g = mapping (λ v → keys g (keys f v)) (λ v → tickets g (tickets f v))
  (λ v → owns g (tickets f v) ∙ cong (keys g) (owns f v))

only-name : (A : G.Ty Γ L.key) → A ≡ G.name
only-name G.name = refl

private
  abstract
    checked-owner : (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ)
      (valid : G.Valid U) (σ : L.Sub Γ Δ) (paid : Scope.SubFit T U σ) (v : L.Var Γ L.ticket) →
      O.owner (O.lower-layout h U) (Q.ticket-slot h (σ v)) ≡
      Q.key-slot h (σ (O.owner (O.lower-layout g T) v))
    checked-owner {Γ} g h T U valid σ paid v = O.licensed h {t = U} valid {k = σ k} {u = σ v} at-owner
      where
      k : L.Var Γ L.key
      k = O.owner (O.lower-layout g T) v
      admitted : G.Has U G.name (σ k)
      admitted = Scope.retag (only-name (G.subTy σ (G.lookup T k))) (paid k)
      at-owner : G.Has U (G.reply (σ k)) (σ v)
      at-owner = G.conv (C.sub-eq σ (O.lookup-owner g T v)) (G.replyF admitted) (paid v)

realize : (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ)
  (valid : G.Valid U) (σ : L.Sub Γ Δ) → Scope.SubFit T U σ →
  Map (O.lower-layout g T) (O.lower-layout h U)
keys (realize g h T U valid σ paid) v = Q.key-slot h (σ v)
tickets (realize g h T U valid σ paid) v = Q.ticket-slot h (σ v)
owns (realize g h T U valid σ paid) = checked-owner g h T U valid σ paid

key-cong : (g : Q.Ground Γ) {x y : L.Term Γ L.key} → x L.≈ y → Q.key-slot g x ≡ Q.key-slot g y
key-cong g {x} {y} e = var-injective _ _
  (L.eq-trans (L.eq-sym (Q.key-eq g x)) (L.eq-trans e (Q.key-eq g y)))

ticket-cong : (g : Q.Ground Γ) {x y : L.Term Γ L.ticket} → x L.≈ y → Q.ticket-slot g x ≡ Q.ticket-slot g y
ticket-cong g {x} {y} e = var-injective _ _
  (L.eq-trans (L.eq-sym (Q.ticket-eq g x)) (L.eq-trans e (Q.ticket-eq g y)))

-- These computation laws apply to arbitrary lambda terms at ground arity.
key-sub : (g : Q.Ground Γ) (h : Q.Ground Δ) (σ : L.Sub Γ Δ) (t : L.Term Γ L.key) →
  Q.key-slot h (L.substT σ t) ≡ Q.key-slot h (σ (Q.key-slot g t))
key-sub g h σ t = key-cong h (S.subst-eq σ (Q.key-eq g t))

ticket-sub : (g : Q.Ground Γ) (h : Q.Ground Δ) (σ : L.Sub Γ Δ) (t : L.Term Γ L.ticket) →
  Q.ticket-slot h (L.substT σ t) ≡ Q.ticket-slot h (σ (Q.ticket-slot g t))
ticket-sub g h σ t = ticket-cong h (S.subst-eq σ (Q.ticket-eq g t))

realize-id : (g : Q.Ground Γ) (T : G.Tel Γ) (V : G.Valid T) →
  realize g g T T V L.idS Scope.identity ≡ identity (O.lower-layout g T)
realize-id g T V = map-path (λ v → refl) (λ v → refl)

realize-then : (g : Q.Ground Γ) (h : Q.Ground Δ) (j : Q.Ground Θ)
  (T : G.Tel Γ) (U : G.Tel Δ) (Z : G.Tel Θ) (W : G.Valid U) (V : G.Valid Z)
  (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ) (c : Scope.SubFit T U σ) (d : Scope.SubFit U Z τ) →
  realize g j T Z V (λ v → L.substT τ (σ v)) (Scope.compose {T = T} {U = U} {Z = Z} {σ = σ} {τ = τ} c d) ≡
  then (realize g h T U W σ c) (realize h j U Z V τ d)
realize-then g h j T U Z W V σ τ c d = map-path
  (λ v → key-sub h j τ (σ v)) (λ v → ticket-sub h j τ (σ v))

realize-cong : (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ)
  (V : G.Valid U) {σ τ : L.Sub Γ Δ} (c : Scope.SubFit T U σ) (d : Scope.SubFit T U τ) →
  (∀ {a} (v : L.Var Γ a) → σ v L.≈ τ v) → realize g h T U V σ c ≡ realize g h T U V τ d
realize-cong g h T U V c d e = map-path (λ v → key-cong h (e v)) (λ v → ticket-cong h (e v))

-- A fresh reply stays fresh. The owner of its target row is allowed to
-- be presented by a different key expression with the same normal slot.
under-keys : {α : O.Layout Γ} {β : O.Layout Δ} → Map α β →
  L.Var (Γ L.▻ L.ticket) L.key → L.Var (Δ L.▻ L.ticket) L.key
under-keys f (L.vs v) = L.vs (keys f v)

under-tickets : {α : O.Layout Γ} {β : O.Layout Δ} → Map α β →
  L.Var (Γ L.▻ L.ticket) L.ticket → L.Var (Δ L.▻ L.ticket) L.ticket
under-tickets f L.vz = L.vz
under-tickets f (L.vs v) = L.vs (tickets f v)

lift-over : {α : O.Layout Γ} {β : O.Layout Δ} (f : Map α β) (k : L.Var Γ L.key)
  (l : L.Var Δ L.key) → l ≡ keys f k → Map (O.ticket α k) (O.ticket β l)
keys (lift-over f k l p) = under-keys f
tickets (lift-over f k l p) = under-tickets f
owns (lift-over f k l p) L.vz = cong L.vs p
owns (lift-over f k l p) (L.vs v) = cong L.vs (owns f v)

lift-reply : {α : O.Layout Γ} {β : O.Layout Δ} (f : Map α β) (k : L.Var Γ L.key) →
  Map (O.ticket α k) (O.ticket β (keys f k))
lift-reply f k = lift-over f k (keys f k) refl

move-slots : {α : O.Layout Γ} {β : O.Layout Δ} → Map α β → Q.Slots Γ → Q.Slots Δ
move-slots f (Q.slots k w d c) = Q.slots (keys f k) (tickets f w) (under-keys f d) (under-tickets f c)

module Paid {Γ Δ} (g : Q.Ground Γ) (h : Q.Ground Δ) (T : G.Tel Γ) (U : G.Tel Δ)
  (V : G.Valid U) (σ : L.Sub Γ Δ) (paid : Scope.SubFit T U σ) where
  f = realize g h T U V σ paid

  lifted-key : (v : L.Var (Γ L.▻ L.ticket) L.key) →
    Q.key-slot (Q.ticketG h) (L.liftS σ v) ≡ under-keys f v
  lifted-key (L.vs v) = key-cong (Q.ticketG h) (S.rename-eq L.wk (Q.key-eq h (σ v)))

  lifted-ticket : (v : L.Var (Γ L.▻ L.ticket) L.ticket) →
    Q.ticket-slot (Q.ticketG h) (L.liftS σ v) ≡ under-tickets f v
  lifted-ticket L.vz = refl
  lifted-ticket (L.vs v) = ticket-cong (Q.ticketG h) (S.rename-eq L.wk (Q.ticket-eq h (σ v)))

  realize-lift : (k : L.Term Γ L.key) (d : G.Has T G.name k) →
    realize (Q.ticketG g) (Q.ticketG h) (G.snoc T (G.reply k)) (G.snoc U (G.reply (L.substT σ k)))
      (G.snocV V (G.replyF (Scope.substituteHas paid d))) (L.liftS σ) (Scope.liftSub {T = T} {U = U} {θ = σ} {A = G.reply k} paid) ≡
    lift-over f (Q.key-slot g k) (Q.key-slot h (L.substT σ k)) (key-sub g h σ k)
  realize-lift k d = map-path lifted-key lifted-ticket

  -- The last two equations use the substitution under the incoming reply.
  selectors : (r : Source.Request T) → Q.lower h (Request.substitute σ paid r) ≡ move-slots f (Q.lower g r)
  selectors r i = Q.slots (key-sub g h σ key i) (ticket-sub g h σ permit i)
    ((key-sub (Q.ticketG g) (Q.ticketG h) (L.liftS σ) destination
     ∙ lifted-key (Q.key-slot (Q.ticketG g) destination)) i)
    ((ticket-sub (Q.ticketG g) (Q.ticketG h) (L.liftS σ) callback
     ∙ lifted-ticket (Q.ticket-slot (Q.ticketG g) callback)) i)
    where open Source.Request r
