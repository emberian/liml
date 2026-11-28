{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFeedback where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
open RP using (Signature)
open Signature
open import InteractionMachine using (Live; offer; react)
import InteractionMachine as IM

private variable ℓ ℓq : Level

Shape : (S : Signature ℓ ℓ ℓ) (Q : World S → Type ℓq) → World S → Type (ℓ-max ℓ ℓq)
Shape S Q s = Σ[ o ∈ Command S s ] ((a : Answer S s o) → Q (next S s o a))

node : ∀ {S : Signature ℓ ℓ ℓ} {s} → Shape S (Live S) s → Live S s
offer (node d) = d .fst
react (node d) a = d .snd a

coiter : ∀ {S : Signature ℓ ℓ ℓ} {Q : World S → Type ℓq}
       → (∀ {s} → Q s → Shape S Q s) → ∀ {s} → Q s → Live S s
offer (coiter δ q) = δ q .fst
react (coiter δ q) a = coiter δ (δ q .snd a)

-- One reply guards one recursive call. Both the new world and the available
-- recursion states may depend on the actual command and its admitted answer.
module Unfold {ℓ ℓq : Level} (S : Signature ℓ ℓ ℓ) (Q : World S → Type ℓq)
              (label : ∀ {s} → Q s → Command S s)
              (advance : ∀ {s} (q : Q s) (a : Answer S s (label q)) → Q (next S s (label q) a)) where

  Interpreter = ∀ {s} → Q s → Live S s

  run : Interpreter
  offer (run q) = label q
  react (run q) a = run (advance q a)

  layer : Interpreter → Interpreter
  layer f q = node (label q , λ a → f (advance q a))

  Equations : Interpreter → Type _
  Equations f = ∀ {s} (q : Q s) → f q ≡ layer f q

  computes : Equations run
  offer (computes q i) = label q
  react (computes q i) a = run (advance q a)

  -- A candidate can respect the equation by a path, including a path of
  -- changing commands, answer types and successor worlds. Give its mapping
  -- cylinder a transition. Both ends then commute strictly with coiteration.
  module Comparison (f : Interpreter) (eq : Equations f) where
    data Cylinder (s : World S) : Type (ℓ-max ℓ ℓq) where
      state : Q s → Cylinder s
      live  : Live S s → Cylinder s
      seam  : (q : Q s) → live (f q) ≡ state q

    on-live : ∀ {s} → Live S s → Shape S Cylinder s
    on-live m = offer m , λ a → live (react m a)

    transition : ∀ {s} → Cylinder s → Shape S Cylinder s
    transition (live m) = on-live m
    transition (state q) = label q , λ a → state (advance q a)
    transition (seam q i) =
      (cong on-live (eq q) ∙ (λ j → label q , λ a → seam (advance q a) j)) i

    interpret : ∀ {s} → Cylinder s → Live S s
    interpret = coiter {S = S} {Q = Cylinder} transition

    live-law : ∀ {s} (m : Live S s) → interpret (live m) ≡ m
    offer (live-law m i) = offer m
    react (live-law m i) a = live-law (react m a) i

    state-law : ∀ {s} (q : Q s) → interpret (state q) ≡ run q
    offer (state-law q i) = label q
    react (state-law q i) a = state-law (advance q a) i

    compares : ∀ {s} (q : Q s) → f q ≡ run q
    compares q = sym (live-law (f q)) ∙ cong interpret (seam q) ∙ state-law q

  unique : (f : Interpreter) → Equations f → ∀ {s} (q : Q s) → f q ≡ run q
  unique = Comparison.compares

-- A mutually recursive resident is supplied by its source rules. A rule
-- exposes a command, then runs a well-founded reply-dependent protocol whose
-- return value designates the next recursive entry. A branch may perform a
-- different number of calls for each answer. Recursion is guarded locally
-- by that entry's exposed event, independently of the other clocks.
module Guarded {ℓ ℓq : Level} (S : Signature ℓ ℓ ℓ) (Q : World S → Type ℓq) where
  module P = RP.Protocol S
  Body = P.Program Q
  Rule = ∀ {s} → Q s → Shape S Body s
  Interpreter = ∀ {s} → Q s → Live S s

  module Solve (rule : Rule) where
    step : ∀ {s} → Body s → Shape S Body s
    step (P.ret q) = rule q
    step (P.call o k) = o , k

    module U = Unfold S Body (λ b → step b .fst) (λ b → step b .snd)

    close : Interpreter
    close q = U.run (P.ret q)

    plug : Interpreter → ∀ {s} → Body s → Live S s
    plug f (P.ret q) = f q
    plug f (P.call o k) = node (o , λ a → plug f (k a))

    -- The source equations are phrased directly over each recursive entry;
    -- an implementation can choose any internal representation.
    unfold-rule : Interpreter → Interpreter
    unfold-rule f q = node (rule q .fst , λ a → plug f (rule q .snd a))

    Laws : Interpreter → Type _
    Laws f = ∀ {s} (q : Q s) → f q ≡ unfold-rule f q

    readback : ∀ {s} (b : Body s) → U.run b ≡ plug close b
    readback (P.ret q) = refl
    offer (readback (P.call o k) i) = o
    react (readback (P.call o k) i) a = readback (k a) i

    solves : Laws close
    offer (solves q i) = rule q .fst
    react (solves q i) a = readback (rule q .snd a) i

    extend : (f : Interpreter) → Laws f → U.Equations (plug f)
    extend f law (P.ret q) = law q
    extend f law (P.call o k) = refl

    unique : (f : Interpreter) → Laws f → ∀ {s} (q : Q s) → f q ≡ close q
    unique f law q = U.unique (plug f) (extend f law) (P.ret q)

    module Cut = IM.Cuts {S = S}

    -- Capture the exact source residual, even inside an unfinished callback.
    -- It lives at the world reached by this history; reinstallation yields
    -- the whole future, including the effect of subsequent feedback turns.
    capture : ∀ {s} (b : Body s) (h : Cut.Prefix (U.run b))
            → Σ[ residual ∈ Body (Cut.cut h) ] (U.run residual ≡ Cut.resume h)
    capture b Cut.here = b , refl
    capture b (Cut.event a h) = capture (step b .snd a) h

    -- A witness for the finite source play takes exactly this many external
    -- events. At its exit the installed future is the named recursive entry
    -- selected by its return value, at the play's dependent end world.
    events : ∀ {s} (b : Body s) → P.Play b → Cut.Prefix (U.run b)
    events (P.ret q) ρ = Cut.here
    events (P.call o k) (a , ρ) = Cut.event a (events (k a) ρ)

    exits : ∀ {s} (b : Body s) (ρ : P.Play b)
          → Path (Σ (World S) (Live S))
             (Cut.cut (events b ρ) , Cut.resume (events b ρ))
             (P.end b ρ , close (P.value b ρ))
    exits (P.ret q) ρ = refl
    exits (P.call o k) (a , ρ) = exits (k a) ρ

    installs : (f : Interpreter) → ∀ {s} (b : Body s)
             → plug f b ≡ IM.Install.prefix S b (λ _ → f)
    offer (installs f (P.ret q) i) = offer (f q)
    react (installs f (P.ret q) i) a = react (f q) a
    offer (installs f (P.call o k) i) = o
    react (installs f (P.call o k) i) a = installs f (k a) i

-- Rename or merge recursive entries. A local proof obligation at each entry
-- suffices for equality of all future behavior. The body comparison is in
-- the dependent pair of a command and its answer-indexed residual programs.
module Rewrite {ℓ ℓq ℓr : Level} (S : Signature ℓ ℓ ℓ)
     (Q : World S → Type ℓq) (R : World S → Type ℓr)
     (old : Guarded.Rule S Q) (new : Guarded.Rule S R)
     (move : ∀ {s} → Q s → R s) where
  private module P = RP.Protocol S
  module Old = Guarded.Solve S Q old
  module New = Guarded.Solve S R new

  rename : ∀ {s} → P.Program Q s → P.Program R s
  rename b = P.bind b (λ _ q → P.ret (move q))

  Changes : Type _
  Changes = ∀ {s} (q : Q s) → new (move q) ≡ (old q .fst , λ a → rename (old q .snd a))

  private
    moved : Guarded.Interpreter S Q
    moved q = New.close (move q)

    body-fusion : ∀ {s} (b : P.Program Q s) → New.plug New.close (rename b) ≡ Old.plug moved b
    body-fusion (P.ret q) = refl
    offer (body-fusion (P.call o k) i) = o
    react (body-fusion (P.call o k) i) a = body-fusion (k a) i

    interpret : ∀ {s} → Shape S (P.Program R) s → Live S s
    interpret d = node (d .fst , λ a → New.plug New.close (d .snd a))

    laws : Changes → Old.Laws moved
    laws e q = New.solves (move q) ∙ cong interpret (e q) ∙
               (λ i → node (old q .fst , λ a → body-fusion (old q .snd a) i))

  -- Applies at every suspended program counter as well as at its entry.
  entry : Changes → ∀ {s} (q : Q s) → New.close (move q) ≡ Old.close q
  entry e = Old.unique moved (laws e)

  residual : Changes → ∀ {s} (b : P.Program Q s) → New.U.run (rename b) ≡ Old.U.run b
  residual e b = New.readback (rename b) ∙ body-fusion b ∙
                 Old.U.unique (Old.plug moved) (Old.extend moved (laws e)) b
