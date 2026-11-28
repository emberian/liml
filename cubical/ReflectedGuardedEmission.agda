{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedEmission where

open import Cubical.Foundations.Prelude hiding (Sub; empty; comp)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
import ReflectedRelationBase
import ReflectedGuardedModel

module For {ℓ m} (Name : Type ℓ) (Edge : Name → Name → Type ℓ)
  (ground : ReflectedRelationBase.Over.Ground Name Edge m) where
  module D = ReflectedGuardedModel.For Name Edge ground
  module E = D.E
  module M = D.M
  module P = D.P
  module G = D.G
  open G.O.S
  open G.O.Ground ground using (World; Ticket)
  open E using (Tree; give; issue; case′; case-true; case-false; at-result; child; emitAt)
  open D using (eval; exec)

  -- Reindexing at a return extends the type path by reply-pull and last-plug.
  -- Both appended segments evaluate pointwise to constant type paths.
  return-shape : ∀ {Γ} (a : Ty (names Γ)) (x : Key Γ) (h : a ≡ reply last) (γ : M.Env Γ) →
    cong (λ t → M.El t γ) (at-result a x h) ≡ (λ i → M.El (h i) (γ , M.val-key x γ))
  return-shape {Γ} a x h γ =
    cong-∙ F p (q ∙ r) ∙ cong (cong F p ∙_) tail ∙ sym (rUnit (cong F p))
    where
    F : Ty Γ → Type m
    F = λ t → M.El t γ
    p : pull a (plug x) ≡ pull (reply last) (plug x)
    p = cong (λ b → pull b (plug x)) h
    q : pull (reply last) (plug x) ≡ reply (at last (plug x))
    q = reply-pull last (plug x)
    r : reply (at last (plug x)) ≡ reply x
    r = cong reply (last-plug x)
    tail : cong F (q ∙ r) ≡ refl
    tail = cong-∙ F q r ∙ sym (rUnit refl)

  -- Under a call the corresponding structural segments are reply-pull
  -- and last-lift. The parent result family remains indexed by every
  -- possible future world, including the answer-dependent continuation.
  result : ∀ {Γ} → M.Env Γ → Ty (names Γ) → World → Type m
  result γ a z = M.El a (γ , z)

  child-shape : ∀ {Γ} (a : Ty (names Γ)) (q : Key Γ) (h : a ≡ reply last)
    (γ : M.Env Γ) (v : Ticket (M.val-key q γ)) →
    cong (result {Γ = Γ ▻ reply q} (γ , v)) (child a q h) ≡ cong (result {Γ = Γ} γ) h
  child-shape {Γ} a q₀ h γ v =
    cong-∙ F p (q ∙ r) ∙ cong (cong F p ∙_) tail ∙ sym (rUnit (cong F p))
    where
    σ : Sub (names (Γ ▻ reply q₀)) (names Γ)
    σ = lift-name (drop {a = reply q₀})
    F : Ty (names (Γ ▻ reply q₀)) → World → Type m
    F = λ t z → M.El t ((γ , v) , z)
    p : pull a σ ≡ pull (reply last) σ
    p = cong (λ b → pull b σ) h
    q : pull (reply last) σ ≡ reply (at last σ)
    q = reply-pull last σ
    r : reply (at last σ) ≡ reply last
    r = cong reply (last-lift (drop {a = reply q₀}))
    tail : cong F (q ∙ r) ≡ refl
    tail = cong-∙ F q r ∙ sym (rUnit refl)

  reline : ∀ {u v} {A : Type u} (B : A → Type v) {s t : A} {p q : s ≡ t}
    {l : B s} {r : B t} → p ≡ q → PathP (λ i → B (p i)) l r → PathP (λ i → B (q i)) l r
  reline B {l = l} {r} eq = subst (λ line → PathP (λ i → B (line i)) l r) eq

  emitted-line : ∀ {Γ x} (a : Ty (names Γ)) (h : a ≡ reply last) (n : Tree Γ x) (γ : M.Env Γ) →
    PathP (λ i → P.Program (λ z → M.El (h i) (γ , z)) (M.val-key x γ))
          (exec (emitAt a h n) γ) (eval n γ)
  emitted-line {x = x} a h (give v) γ i = P.ret (returned i)
    where
    returned = reline (λ z → z) (return-shape a x h γ)
      (symP (D.V.cast-value (sym (at-result a x h)) v γ))
  emitted-line {x = x} a h (issue q w r k) γ i =
    P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → arm v i)
    where
    arm : (v : Ticket (M.val-key q γ)) →
      PathP (λ j → P.Program (λ z → M.El (h j) (γ , z)) (M.val-key r (γ , v)))
            (exec (emitAt _ (child a q h) k) (γ , v)) (eval k (γ , v))
    arm v = reline (λ F → P.Program F (M.val-key r (γ , v)))
      (child-shape a q h γ v) (emitted-line _ (child a q h) k (γ , v))
  emitted-line a h (case′ t l r) γ i =
    G.choose (D.B.test t γ) (emitted-line a h l γ i) (emitted-line a h r γ i)
  emitted-line a h (case-true σ l r i) γ = emitted-line a h l γ
  emitted-line a h (case-false σ l r i) γ = emitted-line a h r γ

  emitted : ∀ {Γ x} (n : Tree Γ x) (γ : M.Env Γ) →
    exec (emitAt (reply last) refl n) γ ≡ eval n γ
  emitted = emitted-line (reply last) refl

  read-correct : ∀ {Γ x} (c : E.Command Γ x (reply last)) (γ : M.Env Γ) →
    eval (E.readAt refl c) γ ≡ exec c γ
  read-correct c γ = sym (emitted (E.readAt refl c) γ) ∙ cong (λ d → exec d γ) (E.recover refl c)

  -- Start from an original reflected command, normalize its request
  -- structure, and run it at any substitution of its open environment.
  original-at : ∀ {Γ Δ x} (c : Cmd Γ x (reply last)) (σ : Sub Δ Γ) (δ : M.Env Δ) →
    eval (E.reindex (E.readAt refl (E.include c)) σ) δ ≡ M.execute c (M.env σ δ)
  original-at c σ δ = D.natural (E.readAt refl (E.include c)) σ δ
                   ∙ read-correct (E.include c) (M.env σ δ)
                   ∙ D.old-correct c (M.env σ δ)
