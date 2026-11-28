{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedModel where

open import Cubical.Foundations.Prelude hiding (Sub; empty; comp)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import ReflectedRelationBase
import ReflectedGuardedCommand
import ReflectedRequestNaturality

module For {ℓ m} (Name : Type ℓ) (Edge : Name → Name → Type ℓ)
  (ground : ReflectedRelationBase.Over.Ground Name Edge m) where
  module E = ReflectedGuardedCommand.For Name Edge
  module G = E.G
  module B = G.At ground
  module V = ReflectedRequestNaturality.For Name Edge ground
  module M = V.M
  module P = M.P
  open G.O.S
  open G.O.Ground ground using (World; Ticket; policy)
  open E hiding (module G)

  exec : ∀ {Γ x a} → Command Γ x a → (γ : M.Env Γ) → P.Program (λ z → M.El a (γ , z)) (M.val-key x γ)
  exec (ret v) γ = P.ret (M.val v γ)
  exec (ask q w r k) γ = P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v))
                                 (λ v → exec k (γ , v))
  exec (test t l r) γ = G.choose (B.test t γ) (exec l γ) (exec r γ)
  exec (yes σ l r i) γ = exec l γ
  exec (no σ l r i) γ = exec r γ

  old-correct : ∀ {Γ x a} (c : Cmd Γ x a) (γ : M.Env Γ) → exec (include c) γ ≡ M.execute c γ
  old-correct (done v) γ = refl
  old-correct (call q w r k) γ i = P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v))
                                           (λ v → old-correct k (γ , v) i)
  old-correct (branch b l r) γ with lower (M.val b γ)
  ... | true = old-correct l γ
  ... | false = old-correct r γ
  old-correct (branch-true l r j) γ = old-correct l γ
  old-correct (branch-false l r j) γ = old-correct r γ

  eval : ∀ {Γ x} → Tree Γ x → (γ : M.Env Γ) → P.Program Ticket (M.val-key x γ)
  eval (give v) γ = P.ret (M.val v γ)
  eval (issue q w r k) γ = P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v))
                                   (λ v → eval k (γ , v))
  eval (case′ a l r) γ = G.choose (B.test a γ) (eval l γ) (eval r γ)
  eval (case-true σ l r i) γ = eval l γ
  eval (case-false σ l r i) γ = eval r γ

  natural : ∀ {Γ Δ x} (c : Tree Γ x) (σ : Sub Δ Γ) (δ : M.Env Δ) →
    eval (reindex c σ) δ ≡ eval c (M.env σ δ)
  natural {x = x} (give v) σ δ = cong P.ret (V.ticket-value x σ v δ)
  natural {x = x} (issue q w r k) σ δ = children ∙ binder
    where
    middle = P.call {A = Ticket} {x = M.val-key x (M.env σ δ)}
      (M.val-key q (M.env σ δ) , M.val w (M.env σ δ) ,
       λ v → M.val-key r (M.env (N.below q σ) (δ , v)))
      (λ v → eval k (M.env (N.below q σ) (δ , v)))
    children : eval (reindex (issue {x = x} q w r k) σ) δ ≡ middle
    children i = P.call
      (M.val-key q (M.env σ δ) , V.permit-value x q σ w δ i ,
       λ v → M.val-key r (M.env (N.below q σ) (δ , v)))
      (λ v → natural k (N.below q σ) (δ , v) i)
    binder : middle ≡ eval (issue {x = x} q w r k) (M.env σ δ)
    binder i = P.call
      (M.val-key q (M.env σ δ) , M.val w (M.env σ δ) ,
       λ v → M.val-key r (V.below-value q σ δ v i))
      (λ v → eval k (V.below-value q σ δ v i))
  natural (case′ a@(G.observe _ _ _) l r) σ δ i =
    G.choose (B.test a (M.env σ δ)) (natural l σ δ i) (natural r σ δ i)
  natural (case-true τ l r j) σ δ = natural l σ δ
  natural (case-false τ l r j) σ δ = natural r σ δ

  private
    fusion : ∀ {k} {A : Type k} (b u v : Bool) (l r : A) →
      G.choose b (G.choose u l r) (G.choose v l r) ≡ G.choose (G.choose b u v) l r
    fusion true u v l r = refl
    fusion false u v l r = refl

  select-correct : ∀ {Γ x} (f : G.Formula Γ) (l r : Tree Γ x) (γ : M.Env Γ) →
    eval (select f l r) γ ≡ G.choose (B.truth f γ) (eval l γ) (eval r γ)
  select-correct (G.lit true) l r γ = refl
  select-correct (G.lit false) l r γ = refl
  select-correct (G.atom a) l r γ = refl
  select-correct (G.if′ b u v) l r γ = select-correct b (select u l r) (select v l r) γ
    ∙ (λ i → G.choose (B.truth b γ) (select-correct u l r γ i) (select-correct v l r γ i))
    ∙ fusion (B.truth b γ) (B.truth u γ) (B.truth v γ) (eval l γ) (eval r γ)
