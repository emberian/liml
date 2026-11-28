{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherPlan where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Bool.Base using (true; false)
import ConversionSyntaxReflected as C
import ConversionSyntaxCompiler
import ReflectedRelationBase as B

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Src = C.Source Atom Edge
  module O = B.Over Atom Edge
  module S = O.S

  -- Closed values of a program sort. A splice stores an actual lexical
  -- substitution. Nothing in a value assumes which run will supply the
  -- receiving environment or the replies.
  data Plan : (Γ : S.Con) → S.Key Γ → S.Ty (S.names Γ) → Type ℓ where
    quoteᶜ : ∀ {Γ x a} → Src.Code Γ x a → Plan Γ x a
    answer : ∀ {Γ x a} → S.Tm Γ (S.pull a (S.plug x)) → Plan Γ x a
    choose : ∀ {Γ x a} → S.Tm Γ (S.bool Γ) → Plan Γ x a → Plan Γ x a → Plan Γ x a
    handoff : ∀ {Γ x a} → C.Channel → (q : S.Key Γ) → S.Tm Γ (S.reply (S.gate x q))
      → (r : S.Key (Γ S.▻ S.reply q))
      → Plan (Γ S.▻ S.reply q) r (S.pull a (S.lift-name S.drop)) → Plan Γ x a
    clock : ∀ {Γ x y a} → x ≡ y → Plan Γ y a → Plan Γ x a
    sequence : ∀ {Γ x a} (b : S.Ty (S.names Γ)) → Plan Γ x b
      → Plan (S.names Γ S.▻ b) (S.at S.last S.drop) (S.pull a (S.lift-name (Src.back b)))
      → Plan Γ x a
    splice : ∀ {Γ Δ y b} (σ : S.Sub Γ Δ) → Plan Δ y b
      → Plan Γ (S.at y σ) (S.pull b (S.lift-name σ))

  module For (m : Level) where
    module K = ConversionSyntaxCompiler.Over Atom Edge m
    open K.F using (module R; Kont; Focused; keyAt; lowerᶜ; test; send; travel; finish; module Execute)
    open R hiding (module O; module S; module Src)

    -- No dynamic function remains in this object tree. Each splice
    -- becomes a register-environment instruction in the existing IR.
    lower-plan : ∀ {Ω Γ x a A γ} → Plan Γ x a → Env Ω Γ γ → Kont γ a A
      → Focused Ω (keyAt γ x) A
    lower-plan (quoteᶜ s) e k = lowerᶜ s e k
    lower-plan {x = x} (answer v) e k = k same (from-key e x) (from-term e v)
    lower-plan (choose b t f) e k = test e b (lower-plan t e k) (lower-plan f e k)
    lower-plan (handoff tag q w r s) e k = send tag e q w r
      (lower-plan s (local (save e) newest) (λ i z v → k (further (later same) i) z v))
    lower-plan (clock p s) e k = travel e p (lower-plan s e k)
    lower-plan (sequence b s t) e k = lower-plan s e (λ i z v →
      lower-plan t (local (named (retain i e) z) v) (λ j w a → k (further i j) w a))
    lower-plan (splice σ s) e k = lower-plan s (project σ e) k

    compile-plan : ∀ {Γ x a} → Plan Γ x a
      → Focused (Root Γ) (keyAt idM x) (λ G row z → O.Sem.El G a (row , z))
    compile-plan {Γ} t = lower-plan t (entry Γ) (λ _ _ v → finish v)

    module At (G : Gnd) where
      module Eval = K.At G
      module Srun = Src.Run G
      module P = Srun.L.P
      open Execute G using (exec)

      perform : ∀ {Γ x a} → Plan Γ x a → (γ : O.Sem.Env G Γ)
        → P.Program (λ z → O.Sem.El G a (γ , z)) (O.Sem.val-key G x γ)
      perform (quoteᶜ s) γ = Srun.run s γ
      perform (answer t) γ = P.ret (O.Sem.val G t γ)
      perform (choose b t f) γ with lower (O.Sem.val G b γ)
      ... | true = perform t γ
      ... | false = perform f γ
      perform (handoff tag q w r s) γ = P.call
        (Srun.query tag (O.Sem.val-key G q γ , O.Sem.val G w γ , λ v → O.Sem.val-key G r (γ , v)))
        (λ v → perform s (γ , v))
      perform (clock {y = y} p s) γ = P.call (Srun.travel _ (cong (λ q → O.Sem.val-key G q γ) p)) (λ _ → perform s γ)
      perform (sequence b s t) γ = P.bind (perform s γ) (λ z v → perform t ((γ , z) , v))
      perform (splice σ t) γ = perform t (O.Sem.env G σ γ)

      staged : ∀ {Ω Γ x a A γ} (s : Plan Γ x a) (e : Env Ω Γ γ) (k : Kont γ a A)
        (resume : Eval.Tail γ a A) → Eval.Agrees {Ω} {Γ} {γ} {a} {A} k resume → (row : Ω G)
        → exec (lower-plan s e k) row ≡ P.bind (perform s (γ G row)) (resume row)
      staged (quoteᶜ s) = Eval.correct s
      staged {x = x} (answer t) e k resume agrees row = agrees same (from-key e x) (from-term e t) row
      staged {γ = γ} (choose b t f) e k resume agrees row with lower (O.Sem.val G b (γ G row))
      ... | true = staged t e k resume agrees row
      ... | false = staged f e k resume agrees row
      staged {γ = γ} (handoff tag q w r s) e k resume agrees row i = P.call
        (Srun.query tag (keyAt γ q G row , O.Sem.val G w (γ G row) , λ v → O.Sem.val-key G r (γ G row , v)))
        (λ v → staged s (local (save e) newest)
          (λ j z a → k (further (later same) j) z a) (λ row → resume (fst row))
          (λ j z a → agrees (further (later same) j) z a) (row , v) i)
      staged {γ = γ} (clock p t) e k resume agrees row i =
        P.call (Srun.travel _ (cong (λ q → keyAt γ q G row) p)) (λ _ → staged t e k resume agrees row i)
      staged {γ = γ} (sequence b s k) e h resume agrees row =
        staged s e (λ i z v → lower-plan k (local (named (retain i e) z) v)
                                  (λ j w a → h (further i j) w a))
          (λ row z v → P.bind (perform k ((γ G row , z) , v)) (resume row))
          (λ {π = π} i z v → staged k (local (named (retain i e) z) v)
            (λ j w a → h (further i j) w a) (λ row → resume (π G row))
            (λ j w a → agrees (further i j) w a)) row
        ∙ sym (P.bind-assoc (perform s (γ G row)) (λ z v → perform k ((γ G row , z) , v)) (resume row))
      staged (splice σ t) e k resume agrees = staged t (project σ e) k resume agrees

      compile-exact : ∀ {Γ x a} (t : Plan Γ x a) (γ : O.Sem.Env G Γ)
        → exec (compile-plan t) γ ≡ perform t γ
      compile-exact {Γ} t γ =
        staged t (entry Γ) (λ _ _ v → finish v) (λ _ _ → P.ret) (λ _ _ _ _ → refl) γ
        ∙ P.bind-unit (perform t γ)
