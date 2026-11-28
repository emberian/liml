{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedClock where

open import Cubical.Foundations.Prelude hiding (empty; Sub)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Unit.Base using (Unit; Unit*; tt; tt*)
open import Cubical.Data.Bool using (Bool; false; true; not; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
import TwoPort as Ports
import ReflectedCalculus

-- One clock, with a named change of clock at the very same endpoint.
module R = ReflectedCalculus.Syntax Unit (λ _ _ → Unit)
open R
clock : ∀ {Γ} → Key Γ
clock = atom tt

turn : ∀ {Γ} → clock {Γ} ≡ clock
turn = equate tt tt tt

Slots : Ports.TwoPort → Type₁
Slots x = Lift {j = ℓ-suc ℓ-zero} (Ports.Address x)

module M = Model Ports.TwoPort Slots (λ _ q → q) (λ _ → Ports.standard)
                 (λ _ _ _ → Ports.swap)

-- This loop is already in the generated context syntax. Its interpretation
-- changes which bit the distinguished object-language variable denotes.
slot : Key empty → Con
slot q = empty ▻ reply q

slot-turn : slot clock ≡ slot clock
slot-turn = cong slot turn

read : M.Env (slot clock) → Bool
read γ = lower (M.val (var {Γ = empty} {a = reply clock}) γ)

read-turn : (γ : M.Env (slot clock)) →
            read (subst M.Env slot-turn γ) ≡ not (read γ)
read-turn γ = sym (fromPathP {A = λ i → Ports.Address (Ports.swap i)}
                     (λ i → lower (snd (subst-filler M.Env slot-turn γ i))))
             ∙ Ports.rename (read γ)

slot-turn-apart : slot-turn ≡ refl → ⊥
slot-turn-apart same-path = true≢false
  (sym (read-turn seed)
   ∙ cong (λ p → read (subst M.Env p seed)) same-path
   ∙ cong read (substRefl {B = M.Env} {x = slot clock} seed))
  where
  seed : M.Env (slot clock)
  seed = tt* , lift false

reply-turn-apart : cong (reply {Γ = empty}) turn ≡ refl → ⊥
reply-turn-apart p = slot-turn-apart (cong (cong (empty ▻_)) p)

turn-apart : turn {empty} ≡ refl → ⊥
turn-apart p = reply-turn-apart (cong (cong reply) p)

-- Use a measured term when a conversion is part of a larger resident:
-- its first projection is object syntax, and its second states exactly
-- what the interpreter reads in every open environment. Each cast below
-- has a constant reading because it is a structural substitution law.
Measured : ∀ {Γ} (a : Ty Γ) → ((γ : M.Env Γ) → M.El a γ) → Type₁
Measured {Γ} a f = Σ[ t ∈ Tm Γ a ] ((γ : M.Env Γ) → M.val t γ ≡ f γ)

cast : ∀ {Γ a b} (p : a ≡ b) {f : (γ : M.Env Γ) → M.El a γ}
           {g : (γ : M.Env Γ) → M.El b γ} →
       PathP (λ i → (γ : M.Env Γ) → M.El (p i) γ) f g →
       Measured a f → Measured b g
cast {Γ} p v (t , observes) .fst = subst (Tm Γ) p t
cast {Γ} p v (t , observes) .snd γ =
  transport (λ i → M.val (subst-filler (Tm Γ) p t i) γ ≡ v i γ) (observes γ)

-- Archive a permit in the local frame. Issue a request at the weakened
-- clock, then return the newly bound remote answer at its reported clock.
module Request (q : Key empty) where
  auth = reply (gate clock q)
  frame = empty ▻ auth
  back : Sub frame empty
  back = drop
  origin = at clock back
  target = at q back

  abstract
    permit₀ : Measured (pull auth back) snd
    permit₀ = var , (λ _ → refl)

    permit₁ : Measured (reply (at (gate clock q) back)) snd
    permit₁ = cast (reply-pull (gate clock q) back) (λ _ → snd) permit₀

    permit : Measured (reply (gate origin target)) snd
    permit = cast (cong reply (gate-pull clock q back)) (λ _ → snd) permit₁

  result = reply (last {Γ = frame})
  after = frame ▻ reply target
  forget : Sub after frame
  forget = drop
  route = at target forget
  carry = lift-name forget
  close = plug route

  -- The dependent reply starts as the newest variable. Each conversion
  -- below changes its type along the substitutions appearing in Cmd.call.
  abstract
    returned₀ : Measured (pull (reply target) forget) snd
    returned₀ = var , (λ _ → refl)

    returned₁ : Measured (reply route) snd
    returned₁ = cast (reply-pull target forget) (λ _ → snd) returned₀

    returned₂ : Measured (reply (at last close)) snd
    returned₂ = cast (cong reply (sym (last-plug route))) (λ _ → snd) returned₁

    returned₃ : Measured (pull (reply last) close) snd
    returned₃ = cast (sym (reply-pull last close)) (λ _ → snd) returned₂

    returned₄ : Measured (pull (reply (at last carry)) close) snd
    returned₄ = cast (cong (λ k → pull (reply k) close) (sym (last-lift forget)))
                     (λ _ → snd) returned₃

    returned : Measured (pull (pull result carry) close) snd
    returned = cast (cong (λ a → pull a close) (sym (reply-pull last carry)))
                    (λ _ → snd) returned₄

  request : Cmd frame origin result
  request = call target (fst permit) route (done (fst returned))

  run : (γ : M.Env frame) → M.P.Program (λ k → M.El result (γ , k)) (M.val-key origin γ)
  run γ = M.execute request γ

  receipt : (γ : M.Env frame) (v : Slots (M.val-key target γ)) → M.P.Play (run γ)
  receipt γ v = v , tt*

  returns-reply : (γ : M.Env frame) (v : Slots (M.val-key target γ)) →
                  M.P.value (run γ) (receipt γ v) ≡ v
  returns-reply γ v = snd returned (γ , v)

  -- Observe the warrant of the request actually emitted by execute.
  head-warrant : ∀ {a x} {A : Ports.TwoPort → Type a} (t : M.P.Program A x) →
                 Type₁
  head-warrant (M.P.ret _) = Unit*
  head-warrant (M.P.call (channel , w , r) k) = Slots channel

  read-warrant : ∀ {a x} {A : Ports.TwoPort → Type a} (t : M.P.Program A x) →
                 head-warrant t
  read-warrant (M.P.ret _) = tt*
  read-warrant (M.P.call (channel , w , r) k) = w

  sends-permit : (γ : M.Env frame) → read-warrant (run γ) ≡ snd γ
  sends-permit γ = snd permit γ

-- Transport a complete archive, including the typed receipt of its run.
-- The two observations are independent data in the same moving fiber.
Archive : Key empty → Type₁
Archive q = Σ[ γ ∈ M.Env (Request.frame q) ] M.P.Play (Request.run q γ)

sent : Archive clock → Bool
sent (γ , ρ) = lower (Request.read-warrant clock (Request.run clock γ))

answered : Archive clock → Bool
answered (γ , ρ) = lower (M.P.value (Request.run clock γ) ρ)

sent-turn : (archive : Archive clock) →
            sent (subst Archive turn archive) ≡ not (sent archive)
sent-turn archive =
  sym (fromPathP {A = λ i → Ports.Address (Ports.swap i)}
    (λ i → lower (Request.read-warrant (turn i)
      (Request.run (turn i) (fst (subst-filler Archive turn archive i)))))) ∙
  Ports.rename (sent archive)

answer-turn : (archive : Archive clock) →
              answered (subst Archive turn archive) ≡ not (answered archive)
answer-turn archive =
  sym (fromPathP {A = λ i → Ports.Address (Ports.swap i)}
    (λ i → let γ , ρ = subst-filler Archive turn archive i
            in lower (M.P.value (Request.run (turn i) γ) ρ))) ∙
  Ports.rename (answered archive)

carry-compose : {a b c : Key empty} (p : a ≡ b) (s : b ≡ c) (z : Archive a) →
                subst Archive (p ∙ s) z ≡ subst Archive s (subst Archive p z)
carry-compose = substComposite Archive

sample : Archive clock
sample = γ , Request.receipt clock γ (lift true)
  where
  γ : M.Env (Request.frame clock)
  γ = tt* , lift false

sample-sent : sent sample ≡ false
sample-sent = cong lower (Request.sends-permit clock (fst sample))

sample-answered : answered sample ≡ true
sample-answered = cong lower (Request.returns-reply clock (fst sample) (lift true))

-- Abstract the potentially large transported receipt before composing its
-- observation equations. Conversion then only compares Boolean endpoints.
private
  flipped : ∀ {a b c : Bool} → a ≡ not b → b ≡ c → a ≡ not c
  flipped p q = p ∙ cong not q

carried-sent : sent (subst Archive turn sample) ≡ true
carried-sent = flipped {a = sent (subst Archive turn sample)} {b = sent sample} {c = false}
                       (sent-turn sample) sample-sent

carried-answered : answered (subst Archive turn sample) ≡ false
carried-answered = flipped {a = answered (subst Archive turn sample)} {b = answered sample} {c = true}
                           (answer-turn sample) sample-answered

-- Change just the request key in a fixed frame. Each side of this square
-- has the same captured environment. The continuation accepts the answer
-- at its *new* type and runs at the world selected by its transported route.
module ChangeKey where
  module C = Request clock
  family = Clause C.origin C.result
  clause : family C.target
  clause = fst C.permit , C.route , done (fst C.returned)

  arc : C.target ≡ C.target
  arc i = at (turn i) C.back

  along : (i : I) → family (arc i)
  along i = subst-filler family arc clause i

  converted-call : C.request ≡ assemble (along i1)
  converted-call = convert-call arc clause

  module At (γ : M.Env C.frame) where
    permit-at : (i : I) → Slots (Ports.swap i)
    permit-at i = M.val (fst (along i)) γ

    permit-flips : lower (permit-at i1) ≡ not (lower (permit-at i0))
    permit-flips = sym (fromPathP {A = λ i → Ports.Address (Ports.swap i)}
                          (λ i → lower (permit-at i))) ∙
                   Ports.rename (lower (permit-at i0))

    module WithAnswer (v : Slots Ports.standard) where
      answer-at : (i : I) → Slots (Ports.swap i)
      answer-at i = subst-filler (λ q → Slots (M.val-key q γ)) arc v i

      reply-flips : lower (answer-at i1) ≡ not (lower v)
      reply-flips = sym (fromPathP {A = λ i → Ports.Address (Ports.swap i)}
                           (λ i → lower (answer-at i))) ∙ Ports.rename (lower v)

      destination : (i : I) → Ports.TwoPort
      destination i = M.val-key (fst (snd (along i))) (γ , answer-at i)

      callback : (i : I) → M.P.Program Slots (destination i)
      callback i = M.execute (snd (snd (along i))) (γ , answer-at i)

      -- At i0 the old callback is already done. Its typed receipt and
      -- value travel with the callback regardless of its normal form at i1.
      receipt-at : (i : I) → M.P.Play (callback i)
      receipt-at i = transport-filler (λ i → M.P.Play (callback i)) tt* i

      arrived : (i : I) → Ports.TwoPort
      arrived i = M.P.end (callback i) (receipt-at i)

      value-at : (i : I) → Slots (arrived i)
      value-at i = M.P.value (callback i) (receipt-at i)

      callback-carries-value : subst Slots (λ i → arrived i) v ≡ value-at i1
      callback-carries-value =
        cong (subst Slots (λ i → arrived i)) (sym (C.returns-reply γ v)) ∙
        fromPathP {A = λ i → Slots (arrived i)} (λ i → value-at i)
