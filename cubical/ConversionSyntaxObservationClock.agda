{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxObservationClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelLift)
open import Cubical.Data.Bool using (Bool; false; true; not; true≢false; isSetBool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd; Σ-cong-equiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr; isSet⊎)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ResidentProtocol as RP
import ConversionSyntaxObservation
import TwoPort as Port

-- A chart accepts clock scripts. Growth adds another copy of the script
-- language, so every inherited history still has its own reply. Both
-- residents acknowledge every clock step and eventually return unit.
Word = List Bool
Command = Bool ⊎ (Bool ⊎ Bool)
pattern select width = inl width
pattern tick bit = inr (inl bit)
pattern publish bit = inr (inr bit)

Reply : Command → Type₀
Reply (select false) = Word
Reply (select true)  = Word ⊎ Word
Reply (tick _) = Unit
Reply (publish _) = Unit

sig : RP.Signature (ℓ-suc ℓ-zero) ℓ-zero ℓ-zero
sig = record { World = Port.TwoPort ; Command = λ _ → Command
             ; Answer = λ _ → Reply ; next = λ w _ _ → w }

One : Port.TwoPort → Type₀
One _ = Unit
module O = ConversionSyntaxObservation.For sig One
module P = O.P
module C = O.C

setCommands : O.SetCommands
setCommands _ = isSet⊎ isSetBool (isSet⊎ isSetBool isSetBool)

-- The chart chooses an address coordinate for its spatial display. A
-- running screenshot may either transport its address or retain its old
-- coordinate. Every tick in a script returns to the same cut.
data Policy : Type₀ where carried pinned : Policy

module At (home : Port.TwoPort) (turn : home ≡ home) (screen : Port.Address home → Bool) where
  route : Bool → home ≡ home
  route false = refl
  route true = turn

  move : Policy → Bool → Port.Address home → Port.Address home
  move carried b = subst Port.Address (route b)
  move pinned _ a = a

  final : Policy → Word → Port.Address home → Port.Address home
  final mode [] a = a
  final mode (b ∷ bs) a = final mode bs (move mode b a)

  clock-path : Word → home ≡ home
  clock-path [] = refl
  clock-path (b ∷ bs) = route b ∙ clock-path bs

  follows-clock : (w : Word) (a : Port.Address home) →
                  final carried w a ≡ subst Port.Address (clock-path w) a
  follows-clock [] a = sym (substRefl {B = Port.Address} {x = home} a)
  follows-clock (b ∷ bs) a = follows-clock bs (move carried b a)
    ∙ sym (substComposite Port.Address (route b) (clock-path bs) a)

  append-clock : (m : Policy) (xs ys : Word) (a : Port.Address home) →
                 final m (xs ++ ys) a ≡ final m ys (final m xs a)
  append-clock m [] ys a = refl
  append-clock m (b ∷ bs) ys a = append-clock m bs ys (move m b a)

  script : Policy → Word → Port.Address home → P.Program One home
  script m [] a = P.call (publish (screen a)) (λ _ → P.ret tt)
  script m (b ∷ bs) a = P.call (tick b) (λ _ → script m bs (move m b a))

  -- Normal form for one reply branch: all clock commands remain in
  -- order, while the final display is represented by its observed bit.
  display-after : Word → Bool → P.Program One home
  display-after [] d = P.call (publish d) (λ _ → P.ret tt)
  display-after (b ∷ bs) d = P.call (tick b) (λ _ → display-after bs d)

  script-form : (m : Policy) (w : Word) (a : Port.Address home) →
                script m w a ≡ display-after w (screen (final m w a))
  script-form m [] a = refl
  script-form m (b ∷ bs) a i = P.call (tick b) (λ _ → script-form m bs (move m b a) i)

  module Image (seed : Port.Address home) where
    recorded : P.Program One home
    recorded = P.call (select false) (λ w → script carried w seed)

    branch : Policy → Reply (select true) → P.Program One home
    branch m (inl w) = script carried w seed
    branch m (inr w) = script m w seed

    grown : Policy → P.Program One home
    grown m = P.call (select true) (branch m)

    -- Equality of the entire archived continuation, for every old word,
    -- transports even experiments with further supplied replies.
    inherited : (m : Policy) (w : Word) →
      C.after 1 recorded (w , tt*) ≡ C.after 1 (grown m) (inl w , tt*)
    inherited m w = refl

    private
      unique : (m : Policy) (w : Word) (a : Port.Address home) → isContr (P.Play (script m w a))
      unique m [] a = (tt , tt*) , λ _ → refl
      unique m (b ∷ bs) a =
        (tt , fst tail) , λ run i → tt , snd tail (snd run) i
        where tail = unique m bs (move m b a)

      unique-branch : (m : Policy) (r : Reply (select true)) → isContr (P.Play (branch m r))
      unique-branch m (inl w) = unique carried w seed
      unique-branch m (inr w) = unique m w seed

      endpoint : (m : Policy) (w : Word) (a : Port.Address home) (run : P.Play (script m w a)) →
                 C.readAt (script m w a) run ≡ (home , tt)
      endpoint m [] a _ = refl
      endpoint m (b ∷ bs) a (_ , u) = endpoint m bs (move m b a) u

    saved-runs : P.Play recorded ≃ Word
    saved-runs = Σ-contractSnd (λ w → unique carried w seed)

    grown-runs : (m : Policy) → P.Play (grown m) ≃ (Word ⊎ Word)
    grown-runs m = Σ-contractSnd (unique-branch m)

    same-readback : (m : Policy) (r : P.Play (grown m)) → C.readAt (grown m) r ≡ (home , tt)
    same-readback m (inl w , tail) = endpoint carried w seed tail
    same-readback m (inr w , tail) = endpoint m w seed tail

    -- Even a proof-relevant predicate on the entire returned (cut, value)
    -- has the same observation space on both implementations. The receipt
    -- remains in the witness, classified by the actual offered script.
    classify-readbacks : ∀ {q} (m : Policy) (Q : Σ Port.TwoPort One → Type q) →
                         C.Obs (grown m) Q ≃ (Reply (select true) × Q (home , tt))
    classify-readbacks m Q = Σ-cong-equiv (grown-runs m)
      (λ run → pathToEquiv (cong Q (same-readback m run)))

    endpoint-observers : ∀ {q} (Q : Σ Port.TwoPort One → Type q) →
                         C.Obs (grown carried) Q ≃ C.Obs (grown pinned) Q
    endpoint-observers Q = classify-readbacks carried Q ∙ₑ invEquiv (classify-readbacks pinned Q)

  -- The experiment records all the clock offers then asks which address
  -- the pending display operation will publish. It never receives that
  -- address in a return value.
  inspect : Word → Bool → O.Probe home
  inspect [] d = O.waiting (publish d)
  inspect (b ∷ bs) d = O.offer (tick b) tt (inspect bs d)

  private
    display-bit : Command → Bool
    display-bit (publish b) = b
    display-bit _ = false

  reads-clock : (m : Policy) (w : Word) (a : Port.Address home) (d : Bool) →
    O.Match (script m w a) (inspect w d) ≃ (screen (final m w a) ≡ d)
  reads-clock m [] a d = propBiimpl→Equiv
    (isOfHLevelLift 1 (setCommands home _ _)) (isSetBool _ _)
    (λ test → cong display-bit (lower test)) (λ p → lift (cong publish p))
  reads-clock m (b ∷ bs) a d =
    O.advance setCommands (tick b) _ tt (inspect bs d)
    ∙ₑ reads-clock m bs (move m b a) d

module Clock = At Port.standard Port.swap (λ a → a)
module Capture = Clock.Image false

-- For any added script there is an experiment measuring its transported
-- port. The common old chart gives the same observations under both
-- policies, even when the inherited script winds around the clock.
fresh : Word → Bool → O.Probe Port.standard
fresh w d = O.offer (select true) (inr w) (Clock.inspect w d)

measure-fresh : (m : Policy) (w : Word) (d : Bool) →
                O.Match (Capture.grown m) (fresh w d) ≃ (Clock.final m w false ≡ d)
measure-fresh m w d = O.advance setCommands (select true) (Capture.branch m) (inr w) (Clock.inspect w d)
                      ∙ₑ Clock.reads-clock m w false d

-- Compute the observable holonomy of *every* new branch. This gives a
-- criterion for all prefix probes on that branch, including experiments
-- that stop halfway through the clock script.
winding : Word → Bool → Bool
winding [] a = a
winding (false ∷ bs) a = winding bs a
winding (true ∷ bs) a = winding bs (not a)

carried-bit : (w : Word) (a : Bool) → Clock.final carried w a ≡ winding w a
carried-bit [] a = refl
carried-bit (false ∷ bs) a = cong (Clock.final carried bs) (substRefl {B = Port.Address} {x = Port.standard} a) ∙ carried-bit bs a
carried-bit (true ∷ bs) a = cong (Clock.final carried bs) (Port.rename a) ∙ carried-bit bs (not a)

pinned-bit : (w : Word) (a : Bool) → Clock.final pinned w a ≡ a
pinned-bit [] a = refl
pinned-bit (b ∷ bs) a = pinned-bit bs a

even-restores : (w : Word) → winding w false ≡ false →
                Capture.branch carried (inr w) ≡ Capture.branch pinned (inr w)
even-restores w e = Clock.script-form carried w false
  ∙ cong (Clock.display-after w) (carried-bit w false ∙ e ∙ sym (pinned-bit w false))
  ∙ sym (Clock.script-form pinned w false)

all-probes-require-even : (w : Word) →
  O.Preserves (Capture.branch carried (inr w)) (Capture.branch pinned (inr w)) → winding w false ≡ false
all-probes-require-even w keep =
  sym (Clock.reads-clock pinned w false d .fst (keep (Clock.inspect w d)
    (invEq (Clock.reads-clock carried w false d) (carried-bit w false))))
  ∙ pinned-bit w false
  where d = winding w false

private
  single = true ∷ []
  prefix₂ : (m : Policy) → C.Trace 2 (Capture.grown m)
  prefix₂ _ = inr single , tt , tt*

  prefix₁ : (m : Policy) → C.Trace 1 (Capture.grown m)
  prefix₁ _ = inr single , tt*

-- Sampling again from the residual reproduces the same typed experiment.
-- The first cut remembers the new reply, the second the completed turn.
sample-twice : (m : Policy) →
  C.refine 1 1 (Capture.grown m) .fst (prefix₂ m) ≡ (prefix₁ m , (tt , tt*))
sample-twice m = refl

at-second-cut : (m : Policy) (d : Bool) →
  O.at-prefix 2 (Capture.grown m) (prefix₂ m) (O.waiting (publish d)) ≡ fresh single d
at-second-cut m d = refl

resample : (m : Policy) (d : Bool) →
  O.at-prefix 1 (Capture.grown m) (prefix₁ m)
    (O.at-prefix 1 (Capture.branch m (inr single)) (tt , tt*) (O.waiting (publish d))) ≡ fresh single d
resample m d = refl

through-checkpoint : (m : Policy) (d : Bool) → O.Match (Capture.grown m) (fresh single d)
  ≃ O.Match (snd (C.after 2 (Capture.grown m) (prefix₂ m))) (O.waiting (publish d))
through-checkpoint m d = O.match-prefix setCommands 2 (Capture.grown m) (prefix₂ m) (O.waiting (publish d))

-- The physical clock loop transports false to true. The two residents
-- share clock commands, reply inventory, terminal cut and final value.
transport-visible : O.Match (Capture.grown carried) (fresh single true)
transport-visible = invEq (through-checkpoint carried true) (lift alignment)
  where
  alignment : Path Command (publish (subst Port.Address Port.swap false)) (publish true)
  alignment i = publish (Port.port₀ i)

pinned-fails : O.Match (Capture.grown pinned) (fresh single true) → ⊥
pinned-fails h = true≢false (sym (measure-fresh pinned single true .fst h))

fresh-inequivalent : Capture.grown carried ≡ Capture.grown pinned → ⊥
fresh-inequivalent eq = pinned-fails (O.sound eq (fresh single true) transport-visible)

-- No proof-relevant query on returned cut/value pairs can implement this
-- prefix experiment uniformly across the two residents.
no-endpoint-query : ∀ {q} (Q : Σ Port.TwoPort One → Type q) →
  ((m : Policy) → C.Obs (Capture.grown m) Q ≃ O.Match (Capture.grown m) (fresh single true)) → ⊥
no-endpoint-query Q implements =
  pinned-fails (implements pinned .fst (Capture.endpoint-observers Q .fst
    (invEq (implements carried) transport-visible)))
