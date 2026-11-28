{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestNaturality where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
import ReflectedRelationBase
import ReflectedRequestSubstitution

module For {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
  (G : ReflectedRelationBase.Over.Ground Atom Edge m) where
  module O = ReflectedRelationBase.Over Atom Edge
  module M = O.Sem G
  module P = M.P
  module N = ReflectedRequestSubstitution.For Atom Edge
  open O.S
  open N using (Normal; give; ask; reindex; cast; casting)
  open O.Ground G using (World; Ticket; policy)

  cast-value : ∀ {Γ} {a b : Ty Γ} (p : a ≡ b) (v : Tm Γ a) (γ : M.Env Γ) →
    PathP (λ i → M.El (p i) γ) (M.val v γ) (M.val (cast p v) γ)
  cast-value p v γ i = M.val (casting p v i) γ

  ticket-value : ∀ {Γ Δ} (q : Key Γ) (σ : Sub Δ Γ) (v : Tm Γ (reply q)) (δ : M.Env Δ) →
    M.val (N.ticket q σ v) δ ≡ M.val v (M.env σ δ)
  ticket-value q σ v δ = sym (cast-value (reply-pull q σ) (inst v σ) δ)

  permit-value : ∀ {Γ Δ} (x q : Key Γ) (σ : Sub Δ Γ)
    (v : Tm Γ (reply (gate x q))) (δ : M.Env Δ) →
    M.val (N.permit x q σ v) δ ≡ M.val v (M.env σ δ)
  permit-value x q σ v δ = sym (cast-value (cong reply (gate-pull x q σ))
                                          (N.ticket (gate x q) σ v) δ)
                         ∙ ticket-value (gate x q) σ v δ

  below-value : ∀ {Γ Δ} (q : Key Γ) (σ : Sub Δ Γ) (δ : M.Env Δ)
    (v : Ticket (M.val-key q (M.env σ δ))) →
    M.env (N.below q σ) (δ , v) ≡ (M.env σ δ , v)
  below-value q σ δ v i = M.env σ δ , result i
    where
    s = cong (λ a → pull a (drop {a = reply (at q σ)})) (sym (reply-pull q σ))
    result = sym (cast-value (ty-comp (reply q) σ drop) (cast s var) (δ , v))
           ∙ sym (cast-value s var (δ , v))

  eval : ∀ {Γ x} → Normal Γ x → (γ : M.Env Γ) → P.Program Ticket (M.val-key x γ)
  eval (give v) γ = P.ret (M.val v γ)
  eval (ask q w r k) γ = P.call
    (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → eval k (γ , v))

  -- The comparison is in the protocol's dependent free program, including
  -- request name, policy-indexed warrant, reply-indexed route and each child.
  natural : ∀ {Γ Δ x} (c : Normal Γ x) (σ : Sub Δ Γ) (δ : M.Env Δ) →
    eval (reindex c σ) δ ≡ eval c (M.env σ δ)
  natural {x = x} (give v) σ δ = cong P.ret (ticket-value x σ v δ)
  natural {x = x} (ask q w r k) σ δ = children ∙ binder
    where
    middle : P.Program Ticket (M.val-key x (M.env σ δ))
    middle = P.call (M.val-key q (M.env σ δ) , M.val w (M.env σ δ) ,
                     λ v → M.val-key r (M.env (N.below q σ) (δ , v)))
                    (λ v → eval k (M.env (N.below q σ) (δ , v)))
    children : eval (reindex (ask {x = x} q w r k) σ) δ ≡ middle
    children i = P.call
      (M.val-key q (M.env σ δ) , permit-value x q σ w δ i ,
       λ v → M.val-key r (M.env (N.below q σ) (δ , v)))
      (λ v → natural k (N.below q σ) (δ , v) i)
    binder : middle ≡ eval (ask {x = x} q w r k) (M.env σ δ)
    binder i = P.call
      (M.val-key q (M.env σ δ) , M.val w (M.env σ δ) ,
       λ v → M.val-key r (below-value q σ δ v i))
      (λ v → eval k (below-value q σ δ v i))

  result-value : ∀ {Γ x} {a b : Ty (names Γ)} (p : a ≡ b) (c : Cmd Γ x a) (γ : M.Env Γ) →
    PathP (λ i → P.Program (λ z → M.El (p i) (γ , z)) (M.val-key x γ))
          (M.execute c γ) (M.execute (N.result-cast p c) γ)
  result-value p c γ i = M.execute (N.result-casting p c i) γ

  emitted : ∀ {Γ x} (c : Normal Γ x) (γ : M.Env Γ) →
    M.execute (N.emit c) γ ≡ eval c γ
  emitted {x = x} (give v) γ = cong P.ret
    (sym (cast-value outer (cast inner v) γ) ∙ sym (cast-value inner v γ))
    where
    inner = cong reply (sym (last-plug x))
    outer = sym (reply-pull last (plug x))
  emitted {x = x} (ask q w r k) γ i = P.call
    (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → arm v i)
    where
    inner = cong reply (sym (last-lift (drop {a = reply q})))
    outer = sym (reply-pull last (lift-name (drop {a = reply q})))
    arm : (v : Ticket (M.val-key q γ)) →
      M.execute (N.result-cast outer (N.result-cast inner (N.emit k))) (γ , v) ≡ eval k (γ , v)
    arm v = sym (result-value outer (N.result-cast inner (N.emit k)) (γ , v))
          ∙ sym (result-value inner (N.emit k) (γ , v)) ∙ emitted k (γ , v)
