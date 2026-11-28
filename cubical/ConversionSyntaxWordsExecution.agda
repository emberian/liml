{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsExecution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ResidentProtocol as RP
import ConversionSyntaxWords as Words

-- Replaying a deterministic vat supplies one concrete receipt of the open
-- interaction tree. The tree can retain arbitrary dependencies on replies.
module Supply {ℓ} (S : RP.Signature ℓ ℓ ℓ)
  (answer : (x : RP.Signature.World S) (o : RP.Signature.Command S x) → RP.Signature.Answer S x o) where
  module P = RP.Protocol S using (World; Program; ret; call; Play; end; value; bind)

  run : ∀ {a} {A : P.World → Type a} {x} → P.Program A x → Σ P.World A
  run {x = x} (P.ret v) = x , v
  run {x = x} (P.call o k) = run (k (answer x o))

  receipt : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) → P.Play p
  receipt (P.ret _) = tt*
  receipt {x = x} (P.call o k) = answer x o , receipt (k (answer x o))

  reads-receipt : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x)
    → (P.end p (receipt p) , P.value p (receipt p)) ≡ run p
  reads-receipt (P.ret _) = refl
  reads-receipt {x = x} (P.call o k) = reads-receipt (k (answer x o))

  run-bind : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} {x}
    (p : P.Program A x) (k : (z : P.World) → A z → P.Program B z) →
    run (P.bind p k) ≡ run (k (fst (run p)) (snd (run p)))
  run-bind (P.ret _) k = refl
  run-bind {x = x} (P.call o h) k = run-bind (h (answer x o)) k

module For {ℓ} (Frame Op Error : Type ℓ) (read : Frame → ℕ → Maybe ℕ)
  (act : Frame → Frame → Op → Error ⊎ Frame) where
  module W = Words.For Frame Op Error read
  open Words using (Phase; Prog; skip; perform; thenP; ifP; Tree; stop; nextT; caseT; compile)
  open W using (State; state; Status; ok; no-cut; paused; refused; entry; at; condition)

  Report = Status × State

  -- Pure word evaluator. A command that reaches the vat always consumes
  -- one unit. Only the success arm adds a cut and a clock entry.
  step : Phase → Op → State → Report
  step ph op st@(state [] tape n) = no-cut ph , st
  step ph op st@(state (c ∷ hs) tape n) with W.certify (at ph (c ∷ hs))
  ... | nothing = no-cut ph , st
  ... | just (o , _) with n
  ... | zero = paused ph op , st
  ... | suc k with act c o op
  ... | inl e = refused ph op e , state (c ∷ hs) tape k
  ... | inr d = ok , state (d ∷ c ∷ hs) (entry ph op o d ∷ tape) k

  bind : (State → Report) → Report → Report
  bind k (ok , st) = k st
  bind k (no-cut ph , st) = no-cut ph , st
  bind k (paused ph op , st) = paused ph op , st
  bind k (refused ph op e , st) = refused ph op e , st

  eval : Prog Op → State → Report
  eval skip s = ok , s
  eval (perform ph op) s = step ph op s
  eval (thenP p q) s = bind (eval q) (eval p s)
  eval (ifP ph ix v p q) s with condition ph ix v s
  ... | nothing = no-cut ph , s
  ... | just true = eval p s
  ... | just false = eval q s

  exec : Tree Op → State → Report
  exec stop s = ok , s
  exec (nextT ph op k) s = bind (exec k) (step ph op s)
  exec (caseT ph ix v p q) s with condition ph ix v s
  ... | nothing = no-cut ph , s
  ... | just true = exec p s
  ... | just false = exec q s

  respond : (s : State) → W.Command s → Error ⊎ Frame
  respond _ (W.attempt {current = current} ph op chosen _) = act current chosen op
  module Vat = Supply W.signature respond

  observe : ∀ {s} → W.P.Program (λ _ → Status) s → Report
  observe p = snd (Vat.run p) , fst (Vat.run p)

  -- The terminal report is extracted from an actual completed play of the
  -- interaction tree, including its final dependent state.
  observed-receipt : ∀ {s} (p : W.P.Program (λ _ → Status) s) →
    (W.P.value p (Vat.receipt p) , W.P.end p (Vat.receipt p)) ≡ observe p
  observed-receipt p = cong (λ z → snd z , fst z) (Vat.reads-receipt p)

  private
    observe-bind : ∀ {s} (p : W.P.Program (λ _ → Status) s)
      (k : (x : State) → Status → W.P.Program (λ _ → Status) x)
      (f : State → Report)
      (h : (x : State) (a : Status) → observe (k x a) ≡ bind f (a , x)) →
      observe (W.P.bind p k) ≡ bind f (observe p)
    observe-bind p k f h = cong (λ r → snd r , fst r) (Vat.run-bind p k)
      ∙ h (fst (Vat.run p)) (snd (Vat.run p))

  step-exact : (ph : Phase) (op : Op) (st : State) →
    observe (W.L.normal (W.step ph op st)) ≡ step ph op st
  step-exact ph op (state [] tape n) = refl
  step-exact ph op (state (c ∷ hs) tape n) with W.certify (at ph (c ∷ hs))
  ... | nothing = refl
  ... | just (o , h) with n
  ... | zero = refl
  ... | suc k with act c o op
  ... | inl e = refl
  ... | inr d = refl

  source-exact : (p : Prog Op) (s : State) → observe (W.L.normal (W.source p s)) ≡ eval p s
  source-exact skip s = refl
  source-exact (perform ph op) s = step-exact ph op s
  source-exact (thenP p q) s =
    observe-bind (W.L.normal (W.source p s)) k (eval q) h
    ∙ cong (bind (eval q)) (source-exact p s)
    where
    k : (x : State) → Status → W.Program x
    k x b = W.L.normal (W.proceedS (W.source q) x b)
    h : (x : State) (b : Status) → observe (k x b) ≡ bind (eval q) (b , x)
    h x ok = source-exact q x
    h x (no-cut _) = refl
    h x (paused _ _) = refl
    h x (refused _ _ _) = refl
  source-exact (ifP ph ix v p q) s with condition ph ix v s
  ... | nothing = refl
  ... | just true = source-exact p s
  ... | just false = source-exact q s

  tree-exact : (t : Tree Op) (s : State) → observe (W.exec t s) ≡ exec t s
  tree-exact stop s = refl
  tree-exact (nextT ph op t) s =
    observe-bind (W.L.normal (W.step ph op s)) (W.proceed (W.exec t)) (exec t) h
    ∙ cong (bind (exec t)) (step-exact ph op s)
    where
    h : (x : State) (b : Status) → observe (W.proceed (W.exec t) x b) ≡ bind (exec t) (b , x)
    h x ok = tree-exact t x
    h x (no-cut _) = refl
    h x (paused _ _) = refl
    h x (refused _ _ _) = refl
  tree-exact (caseT ph ix v p q) s with condition ph ix v s
  ... | nothing = refl
  ... | just true = tree-exact p s
  ... | just false = tree-exact q s

  compile-report : (p : Prog Op) (s : State) → exec (compile p) s ≡ eval p s
  compile-report p s = sym (tree-exact (compile p) s)
    ∙ cong observe (W.compile-exact p s) ∙ source-exact p s

  -- This very execution of the compiled resident returns the source
  -- evaluator's status, final frame history, path entries and fuel.
  compiled-receipt : (p : Prog Op) (s : State) →
    let t = W.exec (compile p) s
        ρ = Vat.receipt t
    in (W.P.value t ρ , W.P.end t ρ) ≡ eval p s
  compiled-receipt p s = observed-receipt (W.exec (compile p) s)
    ∙ cong observe (W.compile-exact p s) ∙ source-exact p s
