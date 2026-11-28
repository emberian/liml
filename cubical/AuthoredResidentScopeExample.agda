{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentScopeExample where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sum.Base using (inr)
open import Cubical.Data.Unit.Base using (tt*)
import AuthoredResidentSyntax as F
open import AuthoredResidentScope
import InternalOperationResident as Resident
import ScopedOperation as O
import ScopedOperationSource as Lex
open Resident.Example using (module P; S; query)

private
  newest : ∀ {n} → F.Expr (suc n)
  newest = F.ref F.here

  previous : ∀ {n} → F.Expr (suc (suc n))
  previous = F.ref (F.there F.here)

  two-back : ∀ {n} → F.Expr (suc (suc (suc n)))
  two-back = F.ref (F.there (F.there F.here))

  closed : F.Env 0
  closed ()

  -- The argument tags the request. Its physical reply supplies both fields.
  older-method : Block provider 0 2
  older-method = method (F.deliver newest previous newest)

  -- Delegate at the actual call world. The resulting scalar badge tags the
  -- final physical query and supplies the law badge in a scalar receipt.
  forwarding-method : Block provider 1 2
  forwarding-method = perform F.here previous
    (method (F.deliver newest previous two-back))

  -- Send the inner operation's exposed field back to the older provider.
  nested-client : Block client 2 0
  nested-client = perform F.here (F.lit false)
    (perform (F.there F.here) newest (answer two-back previous))

nested : F.Mode → Block client 0 0
nested s = local F.scalar (F.lit false) older-method
  (local s (F.lit false) forwarding-method nested-client)

exposed : F.Mode → Bool → Bool
exposed F.scalar badge = badge
exposed F.packet badge = false

dialogue : (s : F.Mode) (w : Bool) → P.Program (Output pair) w
dialogue s w = P.call (query w false) λ first →
  P.call (query (lower (snd first)) false) λ _ →
  P.call (query (exposed s (lower (snd first))) false) λ third →
  P.ret (exposed s (lower (snd first)) , fst third)

private
  module Older = O.One S (op F.scalar false)

  older : Older.Method
  older w a = Machine.run root (receipt F.scalar false w (fst a)) older-method
    (push₂ (fst a , w) closed) w

  root-step : ∀ {w} (t : P.Program (Output pair) w) → P.move refl t ≡ t
  root-step = substRefl {B = P.Program (Output pair)}

  inner-step : ∀ {w} (t : Older.E.Program (Output pair) w) →
    Older.close older (Older.E.move refl t) ≡ Older.close older t
  inner-step t = cong (Older.close older) (substRefl {B = Older.E.Program (Output pair)} t)

  third-query : ∀ bit → P.call {A = Output pair} {x = false} (query bit false)
    (λ r → P.move refl (P.ret (bit , fst r))) ≡
    P.call (query bit false) (λ r → P.ret (bit , fst r))
  third-query bit i = P.call (query bit false) (λ r → root-step (P.ret (bit , fst r)) i)

  last-call : Bool → Older.E.Program (Output pair) false
  last-call bit = Older.E.call (inr (bit , tt*)) λ r →
    Older.E.ret (bit , snd (observe F.scalar false false bit r))

  after-first : Bool → Bool → P.Program (Output pair) false
  after-first badge bit = P.call (query badge false) λ second →
    Older.close older (Older.E.move refl (last-call bit))

  last-two : (badge bit : Bool) → P.move refl (after-first badge bit) ≡
    P.call (query badge false) (λ _ → P.call (query bit false) (λ r → P.ret (bit , fst r)))
  last-two badge bit = root-step (after-first badge bit) ∙
    cong (P.call (query badge false)) (funExt λ second → inner-step (last-call bit) ∙ third-query bit)

machine-dialogue : (s : F.Mode) (w : Bool) → Machine.run root pair (nested s) closed w ≡ dialogue s w
machine-dialogue F.scalar w i = P.call (query w false) (λ r → last-two (lower (snd r)) (lower (snd r)) i)
machine-dialogue F.packet w i = P.call (query w false) (λ r → last-two (lower (snd r)) false i)

compiled-dialogue : (s : F.Mode) (w : Bool) →
  Lex.compile (Written.run root pair (nested s) closed w) ≡ dialogue s w
compiled-dialogue s w = exact root pair (nested s) closed w ∙ machine-dialogue s w

-- Supply a true badge and then a false badge. Both ABIs see the same two
-- replies and issue the same first two commands. Read the third wire tag.
private
  tag : ∀ {w} → P.Program (Output pair) w → Bool
  tag (P.ret _) = false
  tag (P.call q _) = snd (snd q)

  after-second : ∀ {w} → P.Program (Output pair) w → Bool
  after-second (P.ret _) = false
  after-second (P.call _ k) = tag (k (false , lift false))

third-tag : ∀ {w} → P.Program (Output pair) w → Bool
third-tag (P.ret _) = false
third-tag (P.call _ k) = after-second (k (false , lift true))

compiled-distinct : (w : Bool) →
  Lex.compile (Written.run root pair (nested F.scalar) closed w) ≡
  Lex.compile (Written.run root pair (nested F.packet) closed w) → ⊥
compiled-distinct w e = false≢true (cong third-tag
  (sym (compiled-dialogue F.packet w) ∙ sym e ∙ compiled-dialogue F.scalar w))
