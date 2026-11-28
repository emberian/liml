{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWords where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ConversionSyntax
import ResidentProtocol as RP

-- Port selection and first-order control as in HOL's conversionSource.
data Phase : Type₀ where
  now : Phase
  past : ℕ → Phase

data Prog {ℓ} (Op : Type ℓ) : Type ℓ where
  skip : Prog Op
  perform : Phase → Op → Prog Op
  thenP : Prog Op → Prog Op → Prog Op
  ifP : Phase → ℕ → ℕ → Prog Op → Prog Op → Prog Op

data Tree {ℓ} (Op : Type ℓ) : Type ℓ where
  stop : Tree Op
  nextT : Phase → Op → Tree Op → Tree Op
  caseT : Phase → ℕ → ℕ → Tree Op → Tree Op → Tree Op

lower : ∀ {ℓ} {Op : Type ℓ} → Prog Op → Tree Op → Tree Op
lower skip k = k
lower (perform ph op) k = nextT ph op k
lower (thenP p q) k = lower p (lower q k)
lower (ifP ph ix v yes no) k = caseT ph ix v (lower yes k) (lower no k)

compile : ∀ {ℓ} {Op : Type ℓ} → Prog Op → Tree Op
compile p = lower p stop

private
  fetch : ∀ {ℓ} {A : Type ℓ} → ℕ → List A → Maybe A
  fetch _ [] = nothing
  fetch zero (x ∷ _) = just x
  fetch (suc i) (_ ∷ xs) = fetch i xs

  same-word : ℕ → ℕ → Bool
  same-word zero zero = true
  same-word zero (suc _) = false
  same-word (suc _) zero = false
  same-word (suc n) (suc m) = same-word n m

module For {ℓ} (Frame Op Error : Type ℓ) (read : Frame → ℕ → Maybe ℕ) where
  record Entry : Type ℓ where
    constructor entry
    field phase : Phase
          operation : Op
          origin target : Frame

  record State : Type ℓ where
    constructor state
    field history : List Frame
          pathLog : List Entry
          fuel : ℕ
  open State public

  data Status : Type ℓ where
    ok : Status
    no-cut : Phase → Status
    paused : Phase → Op → Status
    refused : Phase → Op → Error → Status

  at : Phase → List Frame → Maybe Frame
  at now = fetch zero
  at (past i) = fetch (suc i)

  condition : Phase → ℕ → ℕ → State → Maybe Bool
  condition ph ix v st = map-Maybe (compare-field v) (at ph (history st))
    where
    matches : ℕ → Maybe ℕ → Bool
    matches _ nothing = false
    matches a (just b) = same-word a b
    compare-field : ℕ → Frame → Bool
    compare-field a f = matches a (read f ix)

  certify : (o : Maybe Frame) → Maybe (Σ[ f ∈ Frame ] (o ≡ just f))
  certify nothing = nothing
  certify (just f) = just (f , refl)

  -- Inhabitants are genuine attempted operations. A call supplies the
  -- present frame and the named cut, even when the latter is historical.
  data Command : State → Type ℓ where
    attempt : ∀ {current hs tape n} (ph : Phase) (op : Op) (chosen : Frame) →
      at ph (current ∷ hs) ≡ just chosen → Command (state (current ∷ hs) tape (suc n))

  Answer = Error ⊎ Frame
  next : ∀ {st} → Command st → Answer → State
  next (attempt {current} {hs} {tape} {n} ph op chosen cut) (inl err) =
    state (current ∷ hs) tape n
  next (attempt {current} {hs} {tape} {n} ph op chosen cut) (inr new) =
    state (new ∷ current ∷ hs) (entry ph op chosen new ∷ tape) n

  outcome : Phase → Op → Answer → Status
  outcome ph op (inl err) = refused ph op err
  outcome ph op (inr _) = ok

  signature : RP.Signature ℓ ℓ ℓ
  RP.Signature.World signature = State
  RP.Signature.Command signature = Command
  RP.Signature.Answer signature _ _ = Answer
  RP.Signature.next signature _ = next

  module L = ConversionSyntax.Language signature using (Script; normal; pure; request; seq)
  module P = RP.Protocol signature using (Program; ret; call; bind; bind-unit; bind-assoc; Play; end; value)

  Script = L.Script (λ _ → Status)
  Program = P.Program (λ _ → Status)

  step : Phase → Op → (st : State) → Script st
  step ph op (state [] tape n) = L.pure (no-cut ph)
  step ph op (state (c ∷ hs) tape n) with certify (at ph (c ∷ hs))
  ... | nothing = L.pure (no-cut ph)
  ... | just (v , cut) with n
  ...   | zero = L.pure (paused ph op)
  ...   | suc budget = L.request (attempt ph op v cut) λ a → L.pure (outcome ph op a)

  proceedS : ((st : State) → Script st) → (st : State) → Status → Script st
  proceedS k st ok = k st
  proceedS _ st (no-cut ph) = L.pure (no-cut ph)
  proceedS _ st (paused ph op) = L.pure (paused ph op)
  proceedS _ st (refused ph op err) = L.pure (refused ph op err)

  branchS : ∀ {st} → Maybe Bool → Phase → Script st → Script st → Script st
  branchS nothing ph _ _ = L.pure (no-cut ph)
  branchS (just true) _ yes no = yes
  branchS (just false) _ yes no = no

  source : Prog Op → (st : State) → Script st
  source skip st = L.pure ok
  source (perform ph op) st = step ph op st
  source (thenP p q) st = L.seq (source p st) (proceedS (source q))
  source (ifP ph ix v p q) st = branchS (condition ph ix v st) ph (source p st) (source q st)

  proceed : ((st : State) → Program st) → (st : State) → Status → Program st
  proceed k st ok = k st
  proceed _ st (no-cut ph) = P.ret (no-cut ph)
  proceed _ st (paused ph op) = P.ret (paused ph op)
  proceed _ st (refused ph op err) = P.ret (refused ph op err)

  branch : ∀ {st} → Maybe Bool → Phase → Program st → Program st → Program st
  branch nothing ph _ _ = P.ret (no-cut ph)
  branch (just true) _ yes no = yes
  branch (just false) _ yes no = no

  exec : Tree Op → (st : State) → Program st
  exec stop st = P.ret ok
  exec (nextT ph op k) st = P.bind (L.normal (step ph op st)) (proceed (exec k))
  exec (caseT ph ix v p q) st = branch (condition ph ix v st) ph (exec p st) (exec q st)

  private
    fuse : (q : (st : State) → Script st) (k : (st : State) → Program st)
      (st : State) (s : Status) →
      proceed (λ x → P.bind (L.normal (q x)) (proceed k)) st s ≡
      P.bind (L.normal (proceedS q st s)) (proceed k)
    fuse q k st ok = refl
    fuse q k st (no-cut _) = refl
    fuse q k st (paused _ _) = refl
    fuse q k st (refused _ _ _) = refl

  -- CPS compilation agrees before the primitive has received any answer.
  -- The equality compares its arguments and the continuation for every
  -- refusal or supplied frame; subsequent calls may depend on these replies.
  lower-exact : (p : Prog Op) (k : Tree Op) (st : State) →
    exec (lower p k) st ≡ P.bind (L.normal (source p st)) (proceed (exec k))
  lower-exact skip k st = refl
  lower-exact (perform ph op) k st = refl
  lower-exact (thenP p q) k st =
      lower-exact p (lower q k) st
    ∙ cong (λ g → P.bind a (proceed g)) (funExt (lower-exact q k))
    ∙ cong (P.bind a) (funExt λ x → funExt (fuse (source q) (exec k) x))
    ∙ sym (P.bind-assoc a (λ x s → L.normal (proceedS (source q) x s)) (proceed (exec k)))
    where a = L.normal (source p st)
  lower-exact (ifP ph ix v yes no) k st with condition ph ix v st
  ... | nothing = refl
  ... | just true = lower-exact yes k st
  ... | just false = lower-exact no k st

  compile-exact : (p : Prog Op) (st : State) → exec (compile p) st ≡ L.normal (source p st)
  compile-exact p st = lower-exact p stop st ∙ cong (P.bind a) (funExt λ x → funExt (unit x)) ∙ P.bind-unit a
    where
    a = L.normal (source p st)
    unit : (x : State) (s : Status) → proceed (exec stop) x s ≡ P.ret s
    unit x ok = refl
    unit x (no-cut _) = refl
    unit x (paused _ _) = refl
    unit x (refused _ _ _) = refl

  -- A worker with private state may choose its next answer using every
  -- previous response. Preserve the attempted calls (including refusals);
  -- pathLog alone contains only the successful moves.
  module Adaptive {m} (Memory : State → Type m)
    (choose : (st : State) → Memory st → (c : Command st) →
      Σ[ a ∈ Answer ] Memory (next c a)) where

    Session : ∀ {st} → Program st → Type (ℓ-max ℓ m)
    Session p = Σ[ ρ ∈ P.Play p ] Memory (P.end p ρ)

    play : ∀ {st} (p : Program st) → Memory st → Session p
    play (P.ret _) mem = tt* , mem
    play {st} (P.call c k) mem with choose st mem c
    ... | a , mem′ with play (k a) mem′
    ... | ρ , last = (a , ρ) , last

    Attempt = Σ[ st ∈ State ] Σ[ c ∈ Command st ] Answer

    attempts : ∀ {st} (p : Program st) → P.Play p → List Attempt
    attempts (P.ret _) _ = []
    attempts {st} (P.call c k) (a , ρ) = (st , c , a) ∷ attempts (k a) ρ

    compile-session : (p : Prog Op) (st : State) (mem : Memory st) →
      PathP (λ i → Session (compile-exact p st i))
        (play (exec (compile p) st) mem) (play (L.normal (source p st)) mem)
    compile-session p st mem i = play (compile-exact p st i) mem

    compile-attempts : (p : Prog Op) (st : State) (mem : Memory st) →
      attempts (exec (compile p) st) (fst (play (exec (compile p) st) mem)) ≡
      attempts (L.normal (source p st)) (fst (play (L.normal (source p st)) mem))
    compile-attempts p st mem i = attempts (compile-exact p st i) (fst (compile-session p st mem i))
