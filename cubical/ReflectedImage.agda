{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedImage where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd; Σ-cong-equiv; Σ-assoc-≃)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (max)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; pred-≤-pred; left-≤-max; right-≤-max; ≤-trans; ¬-<-zero)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Unit.Base using (Unit; tt)
import ResidentLanguage

-- An object-language fetch and interpreter parameterized by typed bindings.
-- The four linked instructions inspect one head, reduce a local instruction,
-- name its request, and install one answer. The program decides when to ask.
module Driver {ℓ : Level} (K : Type ℓ) (E : K → Type ℓ) where
  module M = ResidentLanguage.Machine K E (λ x _ → x)
  open M

  wkT : ∀ {G A t} {B : Fam G} → Tm G A t → Tm (Σ G B) (λ z → A (fst z)) (λ z → t (fst z))
  wkT t = inst t wk

  -- The names of the boot cut and code channel are themselves inputs.
  Auth = Σ Two (λ g → E (old₂ g))
  authCon : Con Auth
  authCon = extend (extend (extend empty name) name) (evidence oldTerm)

  Code : Auth → K
  Code g = new₂ (fst g)

  codeT₀ : Tm Auth (λ _ → K) Code
  codeT₀ = wkT top
  Test = Σ Auth (λ g → E (Code g) → Flag)
  testCon = extend authCon (piT (evidence codeT₀) boolT)
  Quiet = Σ Test (λ g → E (Code (fst g)) → E (Code (fst g)))
  quietCon = extend testCon (piT (evidence (wkT codeT₀)) (evidence (wkT (wkT codeT₀))))
  Select = Σ Quiet (λ g → E (Code (fst (fst g))) → K)
  selectCon = extend quietCon (piT (evidence (wkT (wkT codeT₀))) name)
  channel : Select → K
  channel z = Code (fst (fst (fst z)))
  channelT : Tm Select (λ _ → K) channel
  channelT = wkT (wkT (wkT codeT₀))
  selectorAt : Tm (Σ Select (λ g → E (channel g))) (λ _ → K) (λ z → snd (fst z) (snd z))
  selectorAt = app {B = λ _ → K} (wkT top) top
  Install : Fam Select
  Install z = (c : E (channel z)) → E (snd z c) → E (channel z)
  Frame = Σ Select Install
  frameCon : Con Frame
  frameCon = extend selectCon (piT (evidence channelT)
                 (piT (evidence selectorAt) (evidence (wkT (wkT channelT)))))

  nameOf : Frame → K

  nameOf g = channel (fst g)
  cursorNameT : Tm Frame (λ _ → K) nameOf
  cursorNameT = wkT channelT

  -- The demands of a running image need no source-language literal for a
  -- metacircular evaluator. Only the following typed variables are imported.
  bit : (g : Frame) → E (nameOf g) → Flag
  bit g = snd (fst (fst (fst g)))
  bitT : Tm Frame (λ g → E (nameOf g) → Flag) bit
  bitT = wkT (wkT (wkT top))
  localStep : (g : Frame) → E (nameOf g) → E (nameOf g)
  localStep g = snd (fst (fst g))
  localT : Tm Frame (λ g → E (nameOf g) → E (nameOf g)) localStep
  localT = wkT (wkT top)
  key : (g : Frame) → E (nameOf g) → K
  key g = snd (fst g)
  keyT : Tm Frame (λ g → E (nameOf g) → K) key
  keyT = wkT top

  bootT : Tm Frame (λ _ → K) (λ g → old₂ (fst (fst (fst (fst (fst g))))))
  bootT = wkT (wkT (wkT (wkT (wkT oldTerm))))
  permitT : Tm Frame (λ g → E (meaning bootT g)) (λ g → snd (fst (fst (fst (fst g)))))
  permitT = wkT (wkT (wkT (wkT top)))

  -- A single finite source image can execute as many instructions as its
  -- syntactic budget supplies. On exhaustion it returns the residual image.
  drive : ∀ {G Γ} {σ : G → Frame} → (fuel : ℕ) → Sub G Frame σ →
          ∀ {c} → Tm G (λ g → E (nameOf (σ g))) c → Body Γ (λ g → nameOf (σ g)) E
  drive zero σ c = finish c
  drive {σ = s} (suc n) σ {c = C} c = choose (app {B = λ _ → Flag} (inst bitT σ) c) branch
    where
    query = app {B = λ _ → K} (inst keyT σ) c
    update = app {B = λ z → E (key (s (fst z)) (snd z)) → E (nameOf (s (fst z)))} (inst top σ) c
    branch : Bool → _
    branch false = drive n σ (app {B = λ z → E (nameOf (s (fst z)))} (inst localT σ) c)
    branch true = demand query c (wkT (inst cursorNameT σ))
      (drive n (after σ wk) (app {B = λ z → E (nameOf (s (fst (fst z))))} (wkT update) top))

  fetch : (fuel : ℕ) → Body frameCon (meaning bootT) E
  fetch n = demand cursorNameT permitT (wkT cursorNameT) (drive n wk top)

  interpreter : ℕ → Image frameCon E
  interpreter n = archive (meaning bootT) bootT (evidence top) (fetch n)

  -- Both sides record the full answer sequence and the value at its final
  -- cut. Equality of this pair also transports every predicate on the output.
  Observation : Type ℓ → Type (ℓ-suc ℓ)
  Observation A = Σ[ R ∈ Type ℓ ] (R → A)

  awaitIn : ∀ {A} (Q : Type ℓ) → (Q → Observation A) → Observation A
  awaitIn Q arms = (Σ[ v ∈ Q ] fst (arms v)) , λ { (v , tail) → snd (arms v) tail }

  bounded : (n : ℕ) (f : Frame) → E (nameOf f) → Observation (E (nameOf f))
  bounded zero f c = Unit* , λ _ → c
  bounded (suc n) f c with lower (bit f c)
  ... | false = bounded n f (localStep f c)
  ... | true = awaitIn (E (key f c)) (λ v → bounded n f (snd f c v))

  read : ∀ {G Γ x} → (b : Body {G} Γ x E) → G → Observation (Σ K E)
  read b g = Run b g , λ ρ → stop b g ρ , result b g ρ

  atName : ∀ {k} → Observation (E k) → Observation (Σ K E)
  atName {k} (R , out) = R , λ ρ → k , out ρ

  Event = Σ K E

  log : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → List Event
  log (finish t) g ρ = []
  log (choose flag arms) g ρ = log (arms (lower (meaning flag g))) g ρ
  log (demand q u y k) g (v , ρ) = (meaning q g , v) ∷ log k (g , v) ρ

  logged : ∀ {G Γ x} → (b : Body {G} Γ x E) → G → Observation (List Event × Event)
  logged b g = Run b g , λ ρ → log b g ρ , stop b g ρ , result b g ρ

  prefix : (n : ℕ) (f : Frame) (c : E (nameOf f)) → fst (bounded n f c) → List Event
  prefix zero f c ρ = []
  prefix (suc n) f c with lower (bit f c)
  ... | false = prefix n f (localStep f c)
  ... | true = λ { (v , ρ) → (key f c , v) ∷ prefix n f (snd f c v) ρ }

  journal : (n : ℕ) (f : Frame) (c : E (nameOf f)) → Observation (List Event × Event)
  journal n f c = fst (bounded n f c) , λ ρ → prefix n f c ρ , nameOf f , snd (bounded n f c) ρ

  recordEvent : (q : K) → (E q → Observation (List Event × Event)) → Observation (List Event × Event)
  recordEvent q k = (Σ[ v ∈ E q ] fst (k v)) ,
    λ { (v , ρ) → ((q , v) ∷ fst (snd (k v) ρ)) , snd (snd (k v) ρ) }

  traces : ∀ {G Γ} {s : G → Frame} (n : ℕ) (σ : Sub G Frame s) →
           ∀ {C} (c : Tm G (λ g → E (nameOf (s g))) C) (g : G) →
           logged (drive {Γ = Γ} n σ c) g ≡ journal n (s g) (C g)
  traces zero σ c g = refl
  traces {Γ = Γ} {s} (suc n) σ c g with lower (bit (s g) (meaning c g))
  ... | false = traces {Γ = Γ} n σ (app {B = λ z → E (nameOf (s (fst z)))} (inst localT σ) c) g
  ... | true = λ i → recordEvent _ λ v → traces {Γ = extend Γ (evidence query)} n (after σ wk)
                                    (app {B = λ z → E (nameOf (s (fst (fst z))))} (wkT update) top)
                                    (g , v) i
    where
    query = app {B = λ _ → K} (inst keyT σ) c
    update = app {B = λ z → E (key (s (fst z)) (snd z)) → E (nameOf (s (fst z)))} (inst top σ) c

  factor : ∀ {G Γ} {s : G → Frame} (n : ℕ) (σ : Sub G Frame s) →
           ∀ {C} (c : Tm G (λ g → E (nameOf (s g))) C) (g : G) →
           read (drive {Γ = Γ} n σ c) g ≡ atName (bounded n (s g) (C g))
  factor n σ c g = cong (λ o → fst o , λ ρ → snd (snd o ρ)) (traces n σ c g)

module Reflection {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module L = ResidentLanguage.Machine X F gate

  record Cursor : Type (ℓ-suc ℓ) where
    constructor paused
    field
      {G} : Type ℓ
      {Γ} : L.Con G
      {A} : X → Type ℓ
      code : L.Image Γ A
      environment : G
  open Cursor

  record Request : Type ℓ where
    constructor at
    field
      cut key : X
      warrant : F (gate cut key)
      route : F key → X
  open Request

  data Name : Type (ℓ-suc ℓ) where
    boot source : Name
    service : Request → Name

  Evidence : Name → Type (ℓ-suc ℓ)
  Evidence boot = Unit*
  Evidence source = Cursor
  Evidence (service r) = Lift {j = ℓ-suc ℓ} (F (key r))

  module D = Driver Name Evidence
  module U = D.M

  asking : Cursor → U.Flag
  asking (paused (L.archive _ _ _ (L.finish t)) g) = lift false
  asking (paused (L.archive _ _ _ (L.choose f arms)) g) = lift false
  asking (paused (L.archive _ _ _ (L.demand q p y k)) g) = lift true

  head : Cursor → Name
  head (paused (L.archive _ _ _ (L.finish t)) g) = boot
  head (paused (L.archive _ _ _ (L.choose f arms)) g) = boot
  head (paused (L.archive x _ _ (L.demand q p y k)) g) =
    service (at (x g) (L.meaning q g) (L.meaning p g) (λ v → L.meaning y (g , v)))

  localStep : Cursor → Cursor
  localStep c@(paused (L.archive _ _ _ (L.finish t)) g) = c
  localStep (paused (L.archive x h a (L.choose f arms)) g) =
    paused (L.archive x h a (arms (lower (L.meaning f g)))) g
  localStep c@(paused (L.archive _ _ _ (L.demand q p y k)) g) = c

  answer : (c : Cursor) → Evidence (head c) → Cursor
  answer c@(paused (L.archive _ _ _ (L.finish t)) g) _ = c
  answer c@(paused (L.archive _ _ _ (L.choose f arms)) g) _ = localStep c
  answer (paused (L.archive _ _ a (L.demand q p route k)) g) v =
    paused (L.archive _ route a k) (g , lower v)

  frame : D.Frame
  frame = ((((((tt* , boot) , source) , tt*) , asking) , localStep) , head) , answer

  image = D.interpreter

  Tail : Cursor → Type ℓ
  Tail (paused i g) = L.Run (L.body i) g

  -- Quantifying over observers of typed final values keeps path evidence
  -- visible even when two completed runs stop at the same lower cut.
  Outcome : Type (ℓ-suc ℓ)
  Outcome = Σ[ A ∈ (X → Type ℓ) ] Σ X A

  final : (c : Cursor) → Tail c → Outcome
  final (paused {A = A} i g) ρ = A , L.stop (L.body i) g ρ , L.result (L.body i) g ρ

  Accept : ∀ {j} → (Outcome → Type j) → Cursor → Type (ℓ-max ℓ j)
  Accept p c = Σ[ ρ ∈ Tail c ] p (final c ρ)

  -- User-selected fuel suffices for prefix execution, but a bound adequate
  -- for every possible answer also computes from the archived body itself.
  height : ∀ {G Γ x A} → L.Body {G} Γ x A → ℕ
  height (L.finish _) = zero
  height (L.choose _ arms) = suc (max (height (arms false)) (height (arms true)))
  height (L.demand _ _ _ k) = suc (height k)

  cost : Cursor → ℕ
  cost (paused i _) = height (L.body i)

  Halted : Cursor → Type₀
  Halted (paused (L.archive _ _ _ (L.finish _)) _) = Unit
  Halted (paused (L.archive _ _ _ (L.choose _ _)) _) = Empty.⊥
  Halted (paused (L.archive _ _ _ (L.demand _ _ _ _)) _) = Empty.⊥

  exhausted : (n : ℕ) (c : Cursor) → cost c ≤ n → (ρ : fst (D.bounded n frame c)) →
              Halted (snd (D.bounded n frame c) ρ)
  exhausted zero (paused (L.archive _ _ _ (L.finish _)) _) h ρ = tt
  exhausted zero (paused (L.archive _ _ _ (L.choose _ _)) _) h ρ = Empty.rec (¬-<-zero h)
  exhausted zero (paused (L.archive _ _ _ (L.demand _ _ _ _)) _) h ρ = Empty.rec (¬-<-zero h)
  exhausted (suc n) c@(paused (L.archive _ _ _ (L.finish t)) _) h = exhausted n c zero-≤
  exhausted (suc n) c@(paused (L.archive _ _ _ (L.choose f arms)) g) h =
    exhausted n (localStep c) (≤-trans (arm≤ (lower (L.meaning f g))) (pred-≤-pred h))
    where
    arm≤ : (b : Bool) → height (arms b) ≤ max (height (arms false)) (height (arms true))
    arm≤ false = left-≤-max
    arm≤ true = right-≤-max
  exhausted (suc n) c@(paused (L.archive _ _ _ (L.demand _ _ _ _)) _) h (v , ρ) =
    exhausted n (answer c v) (pred-≤-pred h) ρ

  HaltedAt : Σ Name Evidence → Type₀
  HaltedAt (source , c) = Halted c
  HaltedAt (boot , _) = Empty.⊥
  HaltedAt (service _ , _) = Empty.⊥

  finishes : (n : ℕ) (c : Cursor) → cost c ≤ n →
    let b = D.drive {Γ = U.extend D.frameCon (U.evidence D.cursorNameT)} n U.wk U.top
        o = D.read b (frame , c)
    in (ρ : fst o) → HaltedAt (snd o ρ)
  finishes n c h = subst (λ o → (ρ : fst o) → HaltedAt (snd o ρ))
    (sym (D.factor n U.wk U.top (frame , c))) (exhausted n c h)

  -- A time-sensitive observer can consume the full ordered log as well.
  -- The two bootstrap names are private to the interpreter. Service events
  -- carry the LOWER command, including its precise warrant and clock route.
  Event = Σ[ r ∈ Request ] F (key r)

  project : List D.Event → List Event
  project [] = []
  project ((boot , _) ∷ es) = project es
  project ((source , _) ∷ es) = project es
  project ((service r , v) ∷ es) = (r , lower v) ∷ project es

  source-log : ∀ {G Γ x A} (b : L.Body {G} Γ x A) (g : G) → L.Run b g → List Event
  source-log (L.finish t) _ _ = []
  source-log (L.choose f arms) g ρ = source-log (arms (lower (L.meaning f g))) g ρ
  source-log {x = x} (L.demand q u y k) g (v , ρ) =
    (at (x g) (L.meaning q g) (L.meaning u g) (λ w → L.meaning y (g , w)) , v) ∷ source-log k (g , v) ρ

  history : (c : Cursor) → Tail c → List Event
  history (paused i g) = source-log (L.body i) g

  AcceptHistory : ∀ {j} → (List Event → Outcome → Type j) → Cursor → Type (ℓ-max ℓ j)
  AcceptHistory p c = Σ[ ρ ∈ Tail c ] p (history c ρ) (final c ρ)

  split-log : ∀ {j} (p : List Event → Outcome → Type j) (n : ℕ) (c : Cursor) →
    Σ (fst (D.bounded n frame c)) (λ ρ → AcceptHistory
      (λ es → p (project (D.prefix n frame c ρ) ++ es)) (snd (D.bounded n frame c) ρ))
    ≃ AcceptHistory p c
  split-log p zero c = isoToEquiv (iso snd (λ x → tt* , x) (λ _ → refl) (λ _ → refl))
  split-log p (suc n) c@(paused (L.archive _ _ _ (L.finish t)) g) = split-log p n c
  split-log p (suc n) c@(paused (L.archive _ _ _ (L.choose f arms)) g) = split-log p n (localStep c)
  split-log p (suc n) c@(paused (L.archive x _ a (L.demand q u y k)) g) =
    Σ-assoc-≃ ∙ₑ Σ-cong-equiv unlift (λ v → split-log (λ es → p ((command , lower v) ∷ es)) n (answer c v)) ∙ₑ invEquiv Σ-assoc-≃
    where
    command = at (x g) (L.meaning q g) (L.meaning u g) (λ w → L.meaning y (g , w))
    unlift : Evidence (head c) ≃ F (L.meaning q g)
    unlift = isoToEquiv (iso lower lift (λ _ → refl) (λ _ → refl))

  acceptFrom : ∀ {j} → (List Event → Outcome → Type j) → List Event → D.Event → Type (ℓ-max ℓ j)
  acceptFrom p prefix (source , c) = AcceptHistory (λ es → p (prefix ++ es)) c
  acceptFrom p _ (boot , _) = Unit*
  acceptFrom p _ (service _ , _) = Unit*

  replay : ∀ {j} → (List Event → Outcome → Type j) → D.Observation (List D.Event × D.Event) → Type _
  replay p (R , read) = Σ R (λ ρ → acceptFrom p (project (fst (read ρ))) (snd (read ρ)))

  cursor-history : ∀ {j} (p : List Event → Outcome → Type j) (n : ℕ) (c : Cursor) →
    replay p (D.logged (D.drive {Γ = U.extend D.frameCon (U.evidence D.cursorNameT)} n U.wk U.top)
                       (frame , c)) ≃ AcceptHistory p c
  cursor-history p n c =
    pathToEquiv (cong (replay p) (D.traces n U.wk U.top (frame , c))) ∙ₑ split-log p n c

  interpreter-history : ∀ {j} (p : List Event → Outcome → Type j) (n : ℕ) →
    replay p (D.logged (U.body (image n)) frame) ≃ Σ Cursor (AcceptHistory p)
  interpreter-history p n = Σ-assoc-≃ ∙ₑ Σ-cong-equiv-snd (cursor-history p n)

  -- The receipt accumulated so far together with any acceptable completion
  -- of the residual yields precisely the acceptable complete lower runs.
  split : ∀ {j} (p : Outcome → Type j) (n : ℕ) (c : Cursor) →
          Σ (fst (D.bounded n frame c)) (λ ρ → Accept p (snd (D.bounded n frame c) ρ)) ≃ Accept p c
  split p = split-log (λ _ → p)

  continueAt : ∀ {j} → (Outcome → Type j) → Σ Name Evidence → Type (ℓ-max ℓ j)
  continueAt p (source , c) = Accept p c
  continueAt p (boot , _) = Unit*
  continueAt p (service _ , _) = Unit*

  complete : ∀ {j} → (Outcome → Type j) → D.Observation (Σ Name Evidence) → Type _
  complete p (R , read) = Σ R (λ ρ → continueAt p (read ρ))

  cursor-correct : ∀ {j} (p : Outcome → Type j) (n : ℕ) (c : Cursor) →
    complete p (D.read (D.drive {Γ = U.extend D.frameCon (U.evidence D.cursorNameT)} n U.wk U.top) (frame , c))
    ≃ Accept p c
  cursor-correct p n c =
    pathToEquiv (cong (complete p) (D.factor n U.wk U.top (frame , c))) ∙ₑ split p n c

  -- This is the public image's Run/stop/result through its real initial
  -- fetch. The first receipt is the open lower image and its environment.
  interpreter-correct : ∀ {j} (p : Outcome → Type j) (n : ℕ) →
    complete p (D.read (U.body (image n)) frame) ≃ Σ Cursor (Accept p)
  interpreter-correct p n = Σ-assoc-≃ ∙ₑ Σ-cong-equiv-snd (cursor-correct p n)
