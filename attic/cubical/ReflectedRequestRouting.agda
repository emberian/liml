{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestRouting where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ReflectedRelationBase
import ReflectedRequestComputability

module O = ReflectedRelationBase.Over Unit (λ _ _ → Unit)

Tickets : Bool → Type₀
Tickets false = Bool
Tickets true = Unit

ground : O.Ground ℓ-zero
ground = record { World = Bool ; Ticket = Tickets ; policy = λ _ q → q
                ; point = λ _ → false ; edge = λ _ _ _ → refl }

module C = ReflectedRequestComputability.For Unit (λ _ _ → Unit) ground
module N = C.N
module M = C.M
module V = C.V
open O.S

-- An open dependent function stored in the latest slot. Apply it to the
-- next slot, whose type is the reindexed domain. The result lives under
-- the composite of two source substitutions.
module Imported {Γ} (a : Ty Γ) (b : Ty (Γ ▻ a)) where
  Π = piT a b
  Δ = Γ ▻ Π
  σ : Sub Δ Γ
  σ = drop
  module Apply {c : Ty Δ} (domain : pull a σ ≡ c) where
    Θ = Δ ▻ c
    τ : Sub Θ Δ
    τ = drop
    ρ = comp σ τ
    fn : Tm Θ (pull Π ρ)
    fn = N.cast (ty-comp Π σ τ) (inst var τ)
    slot : Tm Θ (pull a ρ)
    slot = N.cast (ty-comp a σ τ) (N.cast (cong (λ d → pull d τ) (sym domain)) var)
    actual = comp (up ρ a) (single slot)
    result : Tm Θ (pull b actual)
    result = N.cast (ty-comp b (up ρ a) (single slot))
      (app (N.cast (pi-pull a b ρ) fn) slot)

    function-read : (θ : M.Env Θ) → M.val (N.cast (pi-pull a b ρ) fn) θ ≡ snd (fst θ)
    function-read θ = sym (V.cast-value (pi-pull a b ρ) fn θ)
                     ∙ sym (V.cast-value (ty-comp Π σ τ) (inst var τ) θ)

    result-read : (θ : M.Env Θ) →
      M.val result θ ≡ snd (fst θ) (M.val slot θ)
    result-read θ = sym (V.cast-value (ty-comp b (up ρ a) (single slot))
                        (app (N.cast (pi-pull a b ρ) fn) slot) θ)
                  ∙ cong (λ f → f (M.val slot θ)) (function-read θ)

base : Key empty
base = atom tt
B = empty ▻ reply (gate base base)
qB : Key B
qB = at base drop
wB : Tm B (reply (gate qB qB))
wB = N.cast (cong reply (gate-pull base base drop))
            (N.cast (reply-pull (gate base base) drop) var)

module Select = Imported (reply qB) (name _)
A = Select.Δ
qA : Key A
qA = at qB drop
module CallSelect = Select.Apply (reply-pull qB drop)

selected : Key (A ▻ reply qA)
selected = use (N.cast (name-pull CallSelect.actual) CallSelect.result)

module Provide = Imported (reply qA) (reply selected)
Context = Provide.Δ
keyA : Key Context
keyA = at qA drop
module CallProvide = Provide.Apply (reply-pull qA drop)

next : Key (Context ▻ reply keyA)
next = at selected CallProvide.actual
answer : Tm (Context ▻ reply keyA) (reply next)
answer = N.cast (reply-pull selected CallProvide.actual) CallProvide.result

program : N.Normal Context keyA
program = N.ask keyA (N.permit qA qA drop (N.permit qB qB drop wB))
                next (N.give answer)

-- The environment supplies a routing function and a dependent implementation
-- of its result ticket. From the same admitted request, false and true
-- therefore finish in distinct worlds with genuinely different reply types.
selector : M.Env A
selector = (tt* , true) , λ b → b

abstract
  slot-select : (v : Bool) → M.val CallSelect.slot (selector , v) ≡ v
  slot-select v =
    sym (V.cast-value (ty-comp (reply qB) Select.σ CallSelect.τ)
         (N.cast (cong (λ d → pull d CallSelect.τ) (sym (reply-pull qB Select.σ))) var) (selector , v))
    ∙ sym (V.cast-value (cong (λ d → pull d CallSelect.τ) (sym (reply-pull qB Select.σ)))
                        var (selector , v))

  chosen : (v : Bool) → M.val-key selected (selector , v) ≡ v
  chosen v = sym (V.cast-value (name-pull CallSelect.actual) CallSelect.result (selector , v))
           ∙ CallSelect.result-read (selector , v) ∙ slot-select v

serve : (v : Bool) → Tickets v
serve false = true
serve true = tt

at-cut : M.Env Context
at-cut = selector , λ b → serve (M.val-key selected (selector , b))

abstract
  slot-provide : (v : Bool) → M.val CallProvide.slot (at-cut , v) ≡ v
  slot-provide v =
    sym (V.cast-value (ty-comp (reply qA) Provide.σ CallProvide.τ)
         (N.cast (cong (λ d → pull d CallProvide.τ) (sym (reply-pull qA Provide.σ))) var) (at-cut , v))
    ∙ sym (V.cast-value (cong (λ d → pull d CallProvide.τ) (sym (reply-pull qA Provide.σ)))
                        var (at-cut , v))

  routes : (v : Bool) → M.val-key next (at-cut , v) ≡ v
  routes v = chosen (M.val CallProvide.slot (at-cut , v)) ∙ slot-provide v

source : C.C.Expr Context (at keyA ident)
source = C.C.close (C.C.quoteNF program) ident

executable = M.execute (N.emit (C.C.readback source)) at-cut
model = V.eval program at-cut

abstract
  compile : executable ≡ model
  compile = V.emitted (N.reindex (C.C.readback (C.C.quoteNF program)) ident) at-cut
          ∙ V.natural (C.C.readback (C.C.quoteNF program)) ident at-cut
          ∙ cong (λ n → V.eval n at-cut) (C.C.stable program)

play : (v : Bool) → M.P.Play executable
play v = subst M.P.Play (sym compile) (v , tt*)

stops : (v : Bool) → M.P.end executable (play v) ≡ v
stops v = sym (λ i → M.P.end (compile (~ i)) (subst-filler M.P.Play (sym compile) (v , tt*) i)) ∙ routes v
