{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedProgram where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; LiftEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-assoc-≃; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
import ReflectedCalculus
import ReflectedImage

module Hosting {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
               (X : Type m) (F : X → Type m) (policy : X → X → X)
               (interpret-atom : Atom → X)
               (interpret-edge : (a b : Atom) → Edge a b → interpret-atom a ≡ interpret-atom b) where
  module S = ReflectedCalculus.Syntax Atom Edge
  module M = S.Model X F policy interpret-atom interpret-edge
  module P = M.P
  level = ℓ-max ℓ (ℓ-suc m)

  -- The environment and the exact generated command are first-class. The
  -- indices prevent replacing a residual by code at a different cut or family.
  data Closure : (X → Type m) → X → Type level where
    close : ∀ {Γ q a} (c : S.Cmd Γ q a) (γ : M.Env Γ) →
            Closure (λ w → M.El a (γ , w)) (M.val-key q γ)

  meaning : ∀ {A x} → Closure A x → P.Program A x
  meaning (close c γ) = M.execute c γ

  data View {A : X → Type m} (x : X) : Type level where
    returned : A x → View x
    waiting : (r : P.Command x) → ((v : P.Answer x r) → Closure A (P.next x r v)) → View x

  -- Evaluate local tests to the next effect. This is required by the path
  -- constructors that identify a known branch with its chosen arm.
  dispatch : ∀ {Γ q a} (c : S.Cmd Γ q a) (γ : M.Env Γ) →
             View {λ w → M.El a (γ , w)} (M.val-key q γ)
  dispatch (S.done t) γ = returned (M.val t γ)
  dispatch (S.branch b l r) γ with lower (M.val b γ)
  ... | true = dispatch l γ
  ... | false = dispatch r γ
  dispatch (S.call q u route k) γ =
    waiting (M.val-key q γ , M.val u γ , λ v → M.val-key route (γ , v))
            (λ v → close k (γ , v))
  dispatch (S.branch-true l r i) γ = dispatch l γ
  dispatch (S.branch-false l r i) γ = dispatch r γ

  inspect : ∀ {A x} → Closure A x → View {A} x
  inspect (close c γ) = dispatch c γ

  unfold : ∀ {A x} → View {A} x → P.Program A x
  unfold (returned z) = P.ret z
  unfold (waiting o k) = P.call o (λ v → meaning (k v))

  dispatch-correct : ∀ {Γ q a} (c : S.Cmd Γ q a) (γ : M.Env Γ) →
                     unfold (dispatch c γ) ≡ M.execute c γ
  dispatch-correct (S.done t) γ = refl
  dispatch-correct (S.branch b l r) γ with lower (M.val b γ)
  ... | true = dispatch-correct l γ
  ... | false = dispatch-correct r γ
  dispatch-correct (S.call q u route k) γ = refl
  dispatch-correct (S.branch-true l r i) γ = dispatch-correct l γ
  dispatch-correct (S.branch-false l r i) γ = dispatch-correct r γ

  Packed : Type level
  Packed = Σ[ A ∈ (X → Type m) ] Σ[ x ∈ X ] Closure A x
  load : ∀ {Γ q a} → S.Cmd Γ q a → M.Env Γ → Packed
  load c γ = _ , _ , close c γ

  data Name : Type level where
    boot source : Name
    service : (x : X) → P.Command x → Name

  Evidence : Name → Type level
  Evidence boot = Unit*
  Evidence source = Packed
  Evidence (service x o) = Lift {j = level} (P.Answer x o)

  module D = ReflectedImage.Driver Name Evidence
  module U = D.M

  need : ∀ {A x} → View {A} x → U.Flag
  need (returned _) = lift false
  need (waiting _ _) = lift true

  send : ∀ {A x} → View {A} x → Name
  send (returned _) = boot
  send {x = x} (waiting o k) = service x o

  receive : ∀ {A x} (c : Closure A x) (v : View {A} x) → Evidence (send v) → Packed
  receive {A} {x} c (returned _) _ = A , x , c
  receive {A} {x} c (waiting o k) b = A , P.next x o (lower b) , k (lower b)

  frame : D.Frame
  frame = ((((((tt* , boot) , source) , tt*) , λ z → need (inspect (snd (snd z)))) ,
           (λ z → z)) , (λ z → send (inspect (snd (snd z))))) ,
           (λ z → receive (snd (snd z)) (inspect (snd (snd z))))

  image : ℕ → U.Image D.frameCon Evidence
  image = D.interpreter

  -- The complete host receipt includes fetching the code closure. Its second
  -- entry is the actual reply supplied by the external service.
  module OneCall {Γ x a} (q : S.Key Γ) (u : S.Tm Γ (S.reply (S.gate x q)))
                 (route : S.Key (Γ S.▻ S.reply q))
                 (k : S.Cmd (Γ S.▻ S.reply q) route (S.pull a (S.lift-name S.drop)))
                 (γ : M.Env Γ) where
    call = S.call q u route k
    receipt : F (M.val-key q γ) → U.Run (U.body (image 1)) frame
    receipt z = load call γ , lift z , tt*

    resumes : (v : F (M.val-key q γ)) →
              U.result (U.body (image 1)) frame (receipt v) ≡ load k (γ , v)
    resumes v = refl

    at-service : D.key frame (load call γ) ≡
                 service (M.val-key x γ) (M.val-key q γ , M.val u γ , λ v → M.val-key route (γ , v))
    at-service = refl

  -- Observe conversions through the running upper resident. A receipt,
  -- including replies after conversion, and its returned residual form one
  -- dependent path; an observer may inspect the residual closure again.
  after-fetch : (n : ℕ) → U.Body (U.extend D.frameCon (U.evidence D.cursorNameT))
                            (λ z → D.nameOf (fst z)) Evidence
  after-fetch n = D.drive n U.wk U.top

  Receipt : ℕ → Packed → Type level
  Receipt n z = U.Run (after-fetch n) (frame , z)

  output : ∀ n z → Receipt n z → Σ Name Evidence
  output n z ρ = U.stop (after-fetch n) (frame , z) ρ , U.result (after-fetch n) (frame , z) ρ

  module Across {Γ x a} {q q′ : S.Key Γ} (p : q ≡ q′)
                (clause : S.Clause x a q) (γ : M.Env Γ) (n : ℕ) where
    activations : load (S.assemble clause) γ ≡
                  load (S.assemble (subst (S.Clause x a) p clause)) γ
    activations i = load (S.convert-call p clause i) γ

    output-path : (ρ : Receipt n (activations i0)) →
                  output n (activations i0) ρ ≡
                  output n (activations i1) (subst (Receipt n) activations ρ)
    output-path ρ i = output n (activations i) (subst-filler (Receipt n) activations ρ i)

  module Wire {Γ x a} {q q′ : S.Key Γ} (p : q ≡ q′)
              (clause : S.Clause x a q) (γ : M.Env Γ) where
    module T = Across p clause γ 1

    read-reply : (i : I) → Receipt 1 (T.activations i) → F (M.val-key (p i) γ)
    read-reply i ρ = lower (fst ρ)

    sent-warrant : (i : I) → F (policy (M.val-key x γ) (M.val-key (p i) γ))
    sent-warrant i = M.val (fst (subst-filler (S.Clause x a) p clause i)) γ

    sent-key : (i : I) → D.key frame (T.activations i) ≡
      service (M.val-key x γ) (M.val-key (p i) γ , sent-warrant i ,
              λ v → M.val-key (fst (snd (subst-filler (S.Clause x a) p clause i))) (γ , v))
    sent-key i = refl

    carried-warrant : sent-warrant i1 ≡
        subst (λ q → F (policy (M.val-key x γ) (M.val-key q γ))) p (sent-warrant i0)
    carried-warrant = sym (fromPathP {A = λ i → F (policy (M.val-key x γ) (M.val-key (p i) γ))}
                             (λ i → sent-warrant i))

    -- Read the actual service reply on the translated upper execution. Its
    -- value after conversion is transport in the original command's family.
    carried-reply : (ρ : Receipt 1 (T.activations i0)) →
      read-reply i1 (subst (Receipt 1) T.activations ρ) ≡
      subst (λ q → F (M.val-key q γ)) p (read-reply i0 ρ)
    carried-reply ρ = sym (fromPathP {A = λ i → F (M.val-key (p i) γ)}
         (λ i → read-reply i (subst-filler (Receipt 1) T.activations ρ i)))

  inspect-correct : ∀ {A x} (c : Closure A x) → unfold (inspect c) ≡ meaning c
  inspect-correct (close c γ) = dispatch-correct c γ

  -- Q can ask about the particular cut, its dependent value, and its family.
  -- Each lower play with Q factors into a bounded resident run and a remaining
  -- lower play with Q at the residual closure. This holds for every budget.
  module Completion {b : Level} (Q : (A : X → Type m) (x : X) → A x → Type b) where
    Good : ∀ {A x} → P.Program A x → Type (ℓ-max m b)
    Good {A} p = Σ[ ρ ∈ P.Play p ] Q A (P.end p ρ) (P.value p ρ)

    tail : Packed → Type (ℓ-max m b)
    tail (_ , _ , c) = Good (meaning c)

    observed : (o : D.Observation Packed) → Type (ℓ-max level b)
    observed (R , out) = Σ[ ρ ∈ R ] tail (out ρ)

    step : (n : ℕ) {A : X → Type m} {x : X} (c : Closure A x) (v : View {A} x) →
           D.Observation Packed
    step n {A} {x} c v with lower (need v)
    ... | false = D.bounded n frame (A , x , c)
    ... | true = D.awaitIn (Evidence (send v)) (λ r → D.bounded n frame (receive c v r))

    expose : (n : ℕ) {A : X → Type m} {x : X} (c : Closure A x) →
             D.bounded (suc n) frame (A , x , c) ≡ step n c (inspect c)
    expose n c with lower (need (inspect c))
    ... | true = refl
    ... | false = refl

    complete : (n : ℕ) (c : Packed) → observed (D.bounded n frame c) ≃ tail c
    complete zero c = isoToEquiv (iso snd (λ t → tt* , t) (λ _ → refl) (λ _ → refl))
    complete (suc n) z@(A , x , c) =
      pathToEquiv (cong observed (expose n c)) ∙ₑ by-head (inspect c) (inspect-correct c)
      where
      by-head : (v : View {A} x) → unfold v ≡ meaning c → observed (step n c v) ≃ tail z
      by-head (returned y) eq = complete n z
      by-head (waiting o k) eq =
           Σ-assoc-≃
        ∙ₑ Σ-cong-equiv-snd (λ v → complete n (A , P.next x o (lower v) , k (lower v)))
        ∙ₑ Σ-cong-equiv-fst (invEquiv LiftEquiv)
        ∙ₑ invEquiv Σ-assoc-≃
        ∙ₑ pathToEquiv (cong Good eq)

    on-output : Σ Name Evidence → Type (ℓ-max m b)
    on-output (boot , _) = Unit*
    on-output (service _ _ , _) = Unit*
    on-output (source , residual) = tail residual

    resident-complete : (n : ℕ) (z : Packed) →
      (Σ[ ρ ∈ Receipt n z ] on-output (output n z ρ)) ≃ tail z
    resident-complete n z =
      pathToEquiv (cong (λ {(R , out) → Σ[ ρ ∈ R ] on-output (out ρ)})
                       (D.factor {Γ = U.extend D.frameCon (U.evidence D.cursorNameT)}
                                 n U.wk U.top (frame , z)))
      ∙ₑ complete n z

-- A generated, inhabited call whose upper receipt records signed winding.
-- Its context contains the original warrant; the call is open over that
-- context, so the seed can be any ticket. The handler receives a second,
-- independently chosen integer ticket as its answer.
module ClockReceipt where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Int using (ℤ; _+_)
  import Cubical.HITs.S1.Base as Circle
  import ReflectedWinding as W
  module H = Hosting Unit (λ _ _ → Unit) Circle.S¹ Circle.helix (λ _ k → k)
                     (λ _ → Circle.base) (λ _ _ _ → Circle.loop)
  module S = H.S
  module M = H.M
  module Ground = W.At S.empty tt*

  origin : S.Key S.empty
  origin = Ground.origin
  Γ = S.empty S.▻ S.reply (S.gate origin origin)
  clock : S.Key Γ
  clock = S.at origin S.drop
  result-code = S.name (S.names Γ)

  abstract
    permit : S.Tm Γ (S.reply (S.gate clock clock))
    permit = subst (S.Tm Γ) (S.reply-pull (S.gate origin origin) S.drop
                           ∙ cong S.reply (S.gate-pull origin origin S.drop)) S.var

  route : S.Key (Γ S.▻ S.reply clock)
  route = S.at clock S.drop

  clause : S.Clause clock result-code clock
  clause = permit , route , S.done (subst (S.Tm _) (sym result-name) (S.key route))
    where
    result-name : S.pull (S.pull result-code (S.lift-name S.drop)) (S.plug route)
                  ≡ S.name (Γ S.▻ S.reply clock)
    result-name = S.ty-comp result-code (S.lift-name S.drop) (S.plug route)
                ∙ S.name-pull (S.comp (S.lift-name S.drop) (S.plug route))

  module Turn (n seed : ℤ) where
    spin : clock ≡ clock
    spin = cong (λ k → S.at k S.drop) (Ground.replay n)
    env : M.Env Γ
    env = tt* , seed
    module V = H.Wire spin clause env

    receipt : ℤ → H.Receipt 1 (V.T.activations i0)
    receipt z = lift z , tt*

    machine-adds-turns : (z : ℤ) →
      V.read-reply i1 (subst (H.Receipt 1) V.T.activations (receipt z)) ≡ z + n
    machine-adds-turns z = V.carried-reply (receipt z) ∙ Ground.carry-replay n z
