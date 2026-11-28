{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationSource where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSource as Old

-- One authored ticket and the derivation that earns its particular
-- warrant at the written key. A receiver can observe that warrant.
record Operand {Γ} (s : G.Tel Γ) : Type where
  constructor pay
  field
    key : L.Term Γ L.key
    ticket : L.Term Γ L.ticket
    key-typed : G.Has s G.name key
    paid : G.Has s (G.reply key) ticket

-- The same finite tree can carry source operands, normal wire data, or
-- the evaluated paid subjects. Mapping never schedules or executes a read.
data Instructions {ℓ} (Addr : Type) (A : Type ℓ) : Type ℓ where
  send : A → Instructions Addr A
  inspect : Addr → A → Instructions Addr A → Instructions Addr A → Instructions Addr A

map-operands : ∀ {α β Addr} {A : Type α} {B : Type β} → (A → B) → Instructions Addr A → Instructions Addr B
map-operands f (send x) = send (f x)
map-operands f (inspect a p l r) = inspect a (f p) (map-operands f l) (map-operands f r)

map-id : ∀ {α Addr} {A : Type α} (r : Instructions Addr A) → map-operands (λ x → x) r ≡ r
map-id (send x) = refl
map-id (inspect a p l r) i = inspect a p (map-id l i) (map-id r i)

map-compose : ∀ {α β γ Addr} {A : Type α} {B : Type β} {C : Type γ}
  (f : A → B) (g : B → C) (r : Instructions Addr A) →
  map-operands g (map-operands f r) ≡ map-operands (λ x → g (f x)) r
map-compose f g (send x) = refl
map-compose f g (inspect a p l r) i = inspect a (g (f p)) (map-compose f g l i) (map-compose f g r i)

Route : (Addr : Type) {Γ : L.Ctx} → G.Tel Γ → Type
Route Addr s = Instructions Addr (Operand s)

record Frame (Addr : Type) {Γ} (s : G.Tel Γ) : Type where
  constructor ask
  field
    head : Operand s
    after : Route Addr (G.snoc s (G.reply (Operand.key head)))

-- Each existing frame embeds with a silent callback. Its head and leaf
-- retain the precise derivations originally used to pay the two tickets.
embed : ∀ {Addr Γ} {s : G.Tel Γ} → Old.Request s → Frame Addr s
embed r = ask (pay key permit key-typed permit-typed)
  (send (pay destination callback destination-typed callback-typed))
  where open Old.Request r

module Substitution {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) where
  operand : Operand s → Operand u
  operand (pay k t kd td) =
    pay (L.substT σ k) (L.substT σ t) (Z.substituteHas fit kd) (Z.substituteHas fit td)

  route : ∀ {Addr} → Route Addr s → Route Addr u
  route = map-operands operand

-- The environment acts on every typed subject and both arms, including
-- the ordinary callback operands underneath the newest reply binder.
reindex : ∀ {Addr Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) →
  Z.SubFit s u σ → Frame Addr s → Frame Addr u
reindex {s = s} {u} σ f (ask h k) = ask (Substitution.operand σ f h)
  (Substitution.route (L.liftS σ) (Z.liftSub {T = s} {U = u} {A = G.reply (Operand.key h)} f) k)
