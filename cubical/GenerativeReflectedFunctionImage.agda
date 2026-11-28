{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedFunctionImage where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Equiv using (fiber; invEq)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import GenerativeDisplayedFunctions as Functions
import ReflectedRelationBase
import ReflectedRelations
import ReflectedTermTransport

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
  (KeyValue Ticket : Type m) (Answers : KeyValue → Ticket → Type m)
  (policy : KeyValue → KeyValue → KeyValue) (point : Atom → KeyValue)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  module O = ReflectedRelationBase.Over Atom Edge
  open O.S

  raw witnessed : O.Ground m
  raw = record { World = KeyValue ; Ticket = λ _ → Ticket ; policy = policy
               ; point = point ; edge = edge }
  witnessed = record raw { Ticket = λ k → Σ Ticket (Answers k) }
  module Raw = O.Sem raw
  module Witnessed = O.Sem witnessed

  -- Both interpreters run the very same reflected term. The relation on
  -- replies compares raw tickets, allowing arbitrary (higher) Answers.
  projection : O.GroundRel raw witnessed m
  projection = record
    { WorldR = _≡_ ; TicketR = λ _ x y → fst y ≡ x
    ; policyR = λ p q i → policy (p i) (q i)
    ; pointR = λ _ → refl ; edgeR = λ _ _ _ i → refl }
  module R = ReflectedRelations.Interpret.For Atom Edge raw witnessed projection

  module At {Γ} (q : Key Γ) (r : Key (Γ ▻ reply q)) (δ : Witnessed.Env Γ) where
    module F = Functions.Arrow Ticket (Answers (Witnessed.val-key q δ)) (λ _ → Ticket)
      (λ z → Answers (Witnessed.val-key r (δ , z)))

    -- The returned raw function is the raw interpreter's evaluation of t.
    -- The fundamental theorem handles every constructor of reflected Tm.
    -- The key r may itself inspect or otherwise depend on the actual reply.
    factors : (t : Tm Γ (piT (reply q) (reply r)))
      (γ : Raw.Env Γ) → R.envR Γ γ δ → F.Factor (Witnessed.val t δ)
    factors t γ e = Raw.val t γ , λ z → R.Val t γ δ e (fst z) z refl

    represented : (t : Tm Γ (piT (reply q) (reply r)))
      (γ : Raw.Env Γ) → R.envR Γ γ δ → fiber F.realize (Witnessed.val t δ)
    represented t γ e = invEq (F.representation _) (factors t γ e)

  closed : (q : Key empty) (r : Key (empty ▻ reply q)) (t : Tm empty (piT (reply q) (reply r))) →
    At.F.Factor q r tt* (Witnessed.val t tt*)
  closed q r t = At.factors q r tt* t tt* tt*

-- A declared function is the only data supplied by this environment.
-- The written term explicitly applies it to the current reply. We can
-- choose a provider whose output ticket is the input evidence bit.
module Observer where
  module G = Model Unit (λ _ _ → Unit) Unit Bool (λ _ _ → Bool)
                   (λ _ _ → tt) (λ _ → tt) (λ _ _ _ → refl)
  module S = G.O.S
  module M = G.Witnessed
  module Cast = ReflectedTermTransport.Language Unit (λ _ _ → Unit)
  open S

  q : Key empty
  q = atom tt
  A = reply q
  B = reply (at q (drop {a = A}))
  observer-type = piT A B
  Γ = empty ▻ observer-type
  σ = drop {a = observer-type}
  X = pull A σ
  Y = pull B (up σ A)
  declared : Tm Γ (piT X Y)
  declared = Cast.cast (pi-pull A B σ) var

  τ = drop {a = X}
  under-binder : Tm (Γ ▻ X) (piT (pull X τ) (pull Y (up τ X)))
  under-binder = Cast.cast (pi-pull X Y τ) (inst declared τ)
  apply-observer : Tm Γ (piT X (pull (pull Y (up τ X)) (single var)))
  apply-observer = lam (app under-binder var)

  module F = Functions.Arrow Bool (λ _ → Bool) (λ _ → Bool) (λ _ _ → Bool)
  exchange : F.Visible
  exchange (x , h) = h , x
  supplied : M.Env Γ
  supplied = tt* , exchange

  abstract
    computes : M.val apply-observer supplied ≡ exchange
    computes = funExt λ z →
      (λ i → M.val (Cast.cast-filler (pi-pull X Y τ) (inst declared τ) (~ i)) (supplied , z) z)
      ∙ λ i → M.val (Cast.cast-filler (pi-pull A B σ) var (~ i)) supplied z

  outside-image : fiber F.realize (M.val apply-observer supplied) → ⊥
  outside-image v = false≢true (F.same-raw-input exchange (fst (F.representation exchange)
    (fst v , snd v ∙ computes)) false false true)

  -- Exactly the hypothesis used by the open theorem above fails here.
  unrelated : (γ : G.Raw.Env Γ) → G.R.envR Γ γ supplied → ⊥
  unrelated γ e = false≢true
    (snd e false (false , false) refl ∙ sym (snd e false (false , true) refl))
