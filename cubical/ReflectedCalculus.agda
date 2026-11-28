{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedCalculus where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma.Base using (_×_)
import DependentSyntax
import ResidentProtocol as RP

-- The indices below are generated expressions, not ambient families of
-- Agda types. In particular an equation of keys can be used in a type,
-- in a context extension, and in the index of a suspended command.
module Syntax {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  infixl 6 _▻_
  interleaved mutual
    data Con : Type ℓ
    data Key : Con → Type ℓ
    data Ty : Con → Type ℓ
    data Sub : Con → Con → Type ℓ
    data Tm : (Γ : Con) → Ty Γ → Type ℓ

    -- These definitional aliases make constructor indices available while
    -- Agda scope-checks the independently generated mutually indexed sorts.
    ident : ∀ {Γ} → Sub Γ Γ
    comp : ∀ {Γ Δ Θ} → Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
    at : ∀ {Γ Δ} → Key Γ → Sub Δ Γ → Key Δ
    name : (Γ : Con) → Ty Γ
    key : ∀ {Γ} → Key Γ → Tm Γ (name Γ)

    pull : ∀ {Γ Δ} → Ty Γ → Sub Δ Γ → Ty Δ
    data Con where
      empty : Con
      names : Con → Con
      _▻_ : (Γ : Con) → Ty Γ → Con

    up : ∀ {Γ Δ} (σ : Sub Δ Γ) (a : Ty Γ) → Sub (Δ ▻ pull a σ) (Γ ▻ a)
    weaken : ∀ {Γ} {a : Ty Γ} → Sub (Γ ▻ a) Γ
    extend-sub : ∀ {Γ Δ} {a : Ty Γ} (σ : Sub Δ Γ) → Tm Δ (pull a σ) → Sub Δ (Γ ▻ a)

    data Ty where
      nameᶜ bool : (Γ : Con) → Ty Γ
      reply : ∀ {Γ} → Key Γ → Ty Γ
      piT sigmaT : ∀ {Γ} (a : Ty Γ) → Ty (Γ ▻ a) → Ty Γ
      idT : ∀ {Γ} (a : Ty Γ) → Tm Γ a → Tm Γ a → Ty Γ
      codeT : ∀ {Γ} (Δ : Con) → Ty Δ → Ty Γ
      pullᶜ : ∀ {Γ Δ} → Ty Γ → Sub Δ Γ → Ty Δ

    data Sub where
      identᶜ : ∀ {Γ} → Sub Γ Γ
      compᶜ : ∀ {Γ Δ Θ} → Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
      terminal : ∀ {Γ} → Sub Γ empty
      drop : ∀ {Γ} {a : Ty Γ} → Sub (Γ ▻ a) Γ
      drop-name : ∀ {Γ} → Sub (names Γ) Γ
      lift-name : ∀ {Γ Δ} → Sub Δ Γ → Sub (names Δ) (names Γ)
      plug : ∀ {Γ} → Key Γ → Sub Γ (names Γ)
      lift-sub : ∀ {Γ Δ} (σ : Sub Δ Γ) (a : Ty Γ) → Sub (Δ ▻ pull a σ) (Γ ▻ a)
      single : ∀ {Γ} {a : Ty Γ} → Tm Γ a → Sub Γ (Γ ▻ a)
      pair-sub : ∀ {Γ Δ} {a : Ty Γ} (σ : Sub Δ Γ) → Tm Δ (pull a σ) → Sub Δ (Γ ▻ a)
      sub-idˡ : ∀ {Γ Δ} (σ : Sub Δ Γ) → comp ident σ ≡ σ
      sub-idʳ : ∀ {Γ Δ} (σ : Sub Δ Γ) → comp σ ident ≡ σ
      sub-assoc : ∀ {Γ Δ Θ Ξ} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (υ : Sub Ξ Θ) →
                  comp (comp σ τ) υ ≡ comp σ (comp τ υ)

    data Key where
      atom : ∀ {Γ} → Atom → Key Γ
      last : ∀ {Γ} → Key (names Γ)
      use : ∀ {Γ} → Tm Γ (name Γ) → Key Γ
      atᶜ : ∀ {Γ Δ} → Key Γ → Sub Δ Γ → Key Δ
      gate : ∀ {Γ} → Key Γ → Key Γ → Key Γ
      equate : ∀ {Γ} (a b : Atom) → Edge a b → atom {Γ} a ≡ atom b
      key-id : ∀ {Γ} (q : Key Γ) → at q ident ≡ q
      key-comp : ∀ {Γ Δ Θ} (q : Key Γ) (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
                 at (at q σ) τ ≡ at q (comp σ τ)
      last-plug : ∀ {Γ} (q : Key Γ) → at last (plug q) ≡ q
      gate-pull : ∀ {Γ Δ} (x q : Key Γ) (σ : Sub Δ Γ) → at (gate x q) σ ≡ gate (at x σ) (at q σ)
      last-lift : ∀ {Γ Δ} (σ : Sub Δ Γ) → at last (lift-name σ) ≡ last

    data Ty where
      ty-id : ∀ {Γ} (a : Ty Γ) → pull a ident ≡ a
      ty-comp : ∀ {Γ Δ Θ} (a : Ty Γ) (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
                pull (pull a σ) τ ≡ pull a (comp σ τ)
      pi-pull : ∀ {Γ Δ} (a : Ty Γ) (b : Ty (Γ ▻ a)) (σ : Sub Δ Γ) →
                pull (piT a b) σ ≡ piT (pull a σ) (pull b (up σ a))
      -- A family weakened past a fresh binder can forget the supplied
      -- argument, even when the argument has a different type.
      project-type : ∀ {Γ Δ} (a : Ty Γ) {binder : Ty Γ} (σ : Sub Δ Γ) (v : Tm Δ (pull binder σ)) →
                     pull (pull a weaken) (extend-sub σ v) ≡ pull a σ
      reply-pull : ∀ {Γ Δ} (q : Key Γ) (σ : Sub Δ Γ) → pull (reply q) σ ≡ reply (at q σ)
      name-pull : ∀ {Γ Δ} (σ : Sub Δ Γ) → pull (name Γ) σ ≡ name Δ

    data Tm where
      keyᶜ : ∀ {Γ} → Key Γ → Tm Γ (name Γ)
      var : ∀ {Γ} {a : Ty Γ} → Tm (Γ ▻ a) (pull a weaken)
      bit : ∀ {Γ} → Bool → Tm Γ (bool Γ)
      lam : ∀ {Γ a b} → Tm (Γ ▻ a) b → Tm Γ (piT a b)
      app : ∀ {Γ a b} → Tm Γ (piT a b) → (v : Tm Γ a) → Tm Γ (pull b (single v))
      pair : ∀ {Γ a b} (v : Tm Γ a) → Tm Γ (pull b (single v)) → Tm Γ (sigmaT a b)
      fstT : ∀ {Γ a b} → Tm Γ (sigmaT a b) → Tm Γ a
      sndT : ∀ {Γ a b} (v : Tm Γ (sigmaT a b)) → Tm Γ (pull b (single (fstT v)))
      same : ∀ {Γ a} (v : Tm Γ a) → Tm Γ (idT a v v)
      ifT : ∀ {Γ} (b : Ty (Γ ▻ bool Γ)) (flag : Tm Γ (bool Γ)) →
            Tm Γ (pull b (single (bit true))) → Tm Γ (pull b (single (bit false))) →
            Tm Γ (pull b (single flag))
      reverseT : ∀ {Γ a u v} → Tm Γ (idT a u v) → Tm Γ (idT a v u)
      composeT : ∀ {Γ a u v w} → Tm Γ (idT a u v) → Tm Γ (idT a v w) → Tm Γ (idT a u w)
      move : ∀ {Γ a u v} (b : Ty (Γ ▻ a)) → Tm Γ (idT a u v) →
             Tm Γ (pull b (single u)) → Tm Γ (pull b (single v))
      move-square : ∀ {Γ a u v} (b : Ty (Γ ▻ a)) {p q : Tm Γ (idT a u v)} →
                    Tm Γ (idT (idT a u v) p q) → (t : Tm Γ (pull b (single u))) →
                    Tm Γ (idT (pull b (single v)) (move b p t) (move b q t))
      box : ∀ {Γ} (Δ : Con) {a : Ty Δ} → Tm Δ a → Tm Γ (codeT Δ a)
      splice : ∀ {Γ Δ a} → Tm Γ (codeT Δ a) → (σ : Sub Γ Δ) → Tm Γ (pull a σ)
      inst : ∀ {Γ Δ} {a : Ty Γ} → Tm Γ a → (σ : Sub Δ Γ) → Tm Δ (pull a σ)
      key-use : ∀ {Γ} (t : Tm Γ (name Γ)) → key (use t) ≡ t
      tm-id : ∀ {Γ a} (t : Tm Γ a) → PathP (λ i → Tm Γ (ty-id a i)) (inst t ident) t
      tm-comp : ∀ {Γ Δ Θ a} (t : Tm Γ a) (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
                PathP (λ i → Tm Θ (ty-comp a σ τ i)) (inst (inst t σ) τ) (inst t (comp σ τ))
      beta : ∀ {Γ a b} (t : Tm (Γ ▻ a) b) (v : Tm Γ a) → app (lam t) v ≡ inst t (single v)
      beta-move : ∀ {Γ a u} (b : Ty (Γ ▻ a)) (t : Tm Γ (pull b (single u))) →
                  move b (same u) t ≡ t
      inst-var : ∀ {Γ Δ} (a : Ty Γ) (σ : Sub Δ Γ) (v : Tm Δ (pull a σ)) →
                 PathP (λ i → Tm Δ (project-type a σ v i)) (inst var (extend-sub σ v)) v
      inst-lam : ∀ {Γ Δ} (a : Ty Γ) (b : Ty (Γ ▻ a)) (σ : Sub Δ Γ) (k : Tm (Γ ▻ a) b) →
                 PathP (λ i → Tm Δ (pi-pull a b σ i)) (inst (lam k) σ) (lam (inst k (up σ a)))
      if-true : ∀ {Γ} (b : Ty (Γ ▻ bool Γ)) (u : Tm Γ (pull b (single (bit true))))
                (v : Tm Γ (pull b (single (bit false)))) → ifT b (bit true) u v ≡ u
      if-false : ∀ {Γ} (b : Ty (Γ ▻ bool Γ)) (u : Tm Γ (pull b (single (bit true))))
                 (v : Tm Γ (pull b (single (bit false)))) → ifT b (bit false) u v ≡ v
      beta-splice : ∀ {Γ Δ a} (t : Tm Δ a) (σ : Sub Γ Δ) → splice (box Δ t) σ ≡ inst t σ
      beta-fst : ∀ {Γ a b} (u : Tm Γ a) (v : Tm Γ (pull b (single u))) → fstT (pair {b = b} u v) ≡ u
      beta-snd : ∀ {Γ a b} (u : Tm Γ a) (v : Tm Γ (pull b (single u))) →
                  PathP (λ i → Tm Γ (pull b (single (beta-fst {b = b} u v i)))) (sndT (pair {b = b} u v)) v

    data Key where
      use-key : ∀ {Γ} (q : Key Γ) → use (key q) ≡ q

    pull = pullᶜ
    up = lift-sub
    weaken = drop
    extend-sub = pair-sub
    ident = identᶜ
    comp = compᶜ
    at = atᶜ
    name = nameᶜ
    key = keyᶜ

  -- A ranges over a new cut variable. At return it is instantiated at x;
  -- below a request the old context is recovered by forgetting its reply.
  data Cmd : (Γ : Con) → Key Γ → Ty (names Γ) → Type ℓ where
    done : ∀ {Γ x a} → Tm Γ (pull a (plug x)) → Cmd Γ x a
    branch : ∀ {Γ x a} → Tm Γ (bool Γ) → Cmd Γ x a → Cmd Γ x a → Cmd Γ x a
    call : ∀ {Γ x a} (q : Key Γ) → Tm Γ (reply (gate x q)) →
           (r : Key (Γ ▻ reply q)) → Cmd (Γ ▻ reply q) r (pull a (lift-name drop)) → Cmd Γ x a
    branch-true : ∀ {Γ x a} (l r : Cmd Γ x a) → branch (bit true) l r ≡ l
    branch-false : ∀ {Γ x a} (l r : Cmd Γ x a) → branch (bit false) l r ≡ r

  -- Substituting equal keys changes all four judgments of a call. This
  -- type packages the entire dependent syntax, before any interpretation.
  Clause : ∀ {Γ} (x : Key Γ) (a : Ty (names Γ)) (q : Key Γ) → Type ℓ
  Clause {Γ} x a q = Tm Γ (reply (gate x q)) ×
     (Σ[ r ∈ Key (Γ ▻ reply q) ] Cmd (Γ ▻ reply q) r (pull a (lift-name drop)))

  assemble : ∀ {Γ x a q} → Clause {Γ} x a q → Cmd Γ x a
  assemble {q = q} (u , r , k) = call q u r k

  convert-call : ∀ {Γ x a} {q q′ : Key Γ} (p : q ≡ q′) (c : Clause x a q) →
                 assemble c ≡ assemble (subst (Clause x a) p c)
  convert-call {x = x} {a} p c i =
    assemble (subst-filler (Clause x a) p c i)

  module Model {m : Level} (X : Type m) (F : X → Type m) (policy : X → X → X)
               (interpret-atom : Atom → X)
               (interpret-edge : (a b : Atom) → Edge a b → interpret-atom a ≡ interpret-atom b) where
    module Base = DependentSyntax.Language X F
    signature : RP.Signature m m m
    RP.Signature.World signature = X
    RP.Signature.Command signature x = Σ[ q ∈ X ] (F (policy x q) × (F q → X))
    RP.Signature.Answer signature x (q , u , r) = F q
    RP.Signature.next signature x (q , u , r) = r
    module P = RP.Protocol signature

    mutual
      Env : Con → Type m
      Env empty = Unit*
      Env (names Γ) = Env Γ × X
      Env (Γ ▻ a) = Σ (Env Γ) (El a)

      El : ∀ {Γ} → Ty Γ → Env Γ → Type m
      El (nameᶜ Γ) γ = X
      El (bool Γ) γ = Lift {j = m} Bool
      El (reply q) γ = F (val-key q γ)
      El (piT a b) γ = (v : El a γ) → El b (γ , v)
      El (sigmaT a b) γ = Σ[ v ∈ El a γ ] El b (γ , v)
      El (idT a u v) γ = val u γ ≡ val v γ
      El (codeT Δ a) γ = Base.Closure (El a)
      El (pullᶜ a σ) γ = El a (env σ γ)
      El (ty-id a i) γ = El a γ
      El (ty-comp a σ τ i) γ = El a (env σ (env τ γ))
      El (pi-pull a b σ i) γ = (v : El a (env σ γ)) → El b (env σ γ , v)
      El (project-type a σ v i) γ = El a (env σ γ)
      El (reply-pull q σ i) γ = F (val-key q (env σ γ))
      El (name-pull σ i) γ = X

      env : ∀ {Γ Δ} → Sub Δ Γ → Env Δ → Env Γ
      env identᶜ γ = γ
      env (compᶜ σ τ) γ = env σ (env τ γ)
      env terminal γ = tt*
      env drop γ = fst γ
      env drop-name γ = fst γ
      env (lift-name σ) (γ , x) = env σ γ , x
      env (plug q) γ = γ , val-key q γ
      env (lift-sub σ a) (γ , v) = env σ γ , v
      env (single v) γ = γ , val v γ
      env (pair-sub σ v) γ = env σ γ , val v γ
      env (sub-idˡ σ i) γ = env σ γ
      env (sub-idʳ σ i) γ = env σ γ
      env (sub-assoc σ τ υ i) γ = env σ (env τ (env υ γ))

      val-key : ∀ {Γ} → Key Γ → Env Γ → X
      val-key (atom a) γ = interpret-atom a
      val-key last γ = snd γ
      val-key (use v) γ = val v γ
      val-key (atᶜ q σ) γ = val-key q (env σ γ)
      val-key (gate x q) γ = policy (val-key x γ) (val-key q γ)
      val-key (equate a b e i) γ = interpret-edge a b e i
      val-key (key-id q i) γ = val-key q γ
      val-key (key-comp q σ τ i) γ = val-key q (env σ (env τ γ))
      val-key (last-plug q i) γ = val-key q γ
      val-key (use-key q i) γ = val-key q γ
      val-key (gate-pull x q σ i) γ = policy (val-key x (env σ γ)) (val-key q (env σ γ))
      val-key (last-lift σ i) γ = snd γ

      val : ∀ {Γ a} → Tm Γ a → (γ : Env Γ) → El a γ
      val (keyᶜ q) γ = val-key q γ
      val var γ = snd γ
      val (bit b) γ = lift b
      val (lam t) γ v = val t (γ , v)
      val (app f v) γ = val f γ (val v γ)
      val (pair u v) γ = val u γ , val v γ
      val (fstT t) γ = fst (val t γ)
      val (sndT t) γ = snd (val t γ)
      val (same v) γ = refl
      val (ifT b flag u v) γ = Base.caseFlag (λ x → El b (γ , x)) (val flag γ) (val u γ) (val v γ)
      val (reverseT p) γ = sym (val p γ)
      val (composeT p q) γ = val p γ ∙ val q γ
      val (move b p t) γ = subst (λ x → El b (γ , x)) (val p γ) (val t γ)
      val (move-square b h t) γ = cong (λ p → subst (λ x → El b (γ , x)) p (val t γ)) (val h γ)
      val (box Δ t) γ = Base.suspend (val t)
      val (splice t σ) γ = Base.resume (val t γ) (env σ γ)
      val (inst t σ) γ = val t (env σ γ)
      val (key-use t i) γ = val t γ
      val (tm-id t i) γ = val t γ
      val (tm-comp t σ τ i) γ = val t (env σ (env τ γ))
      val (beta t v i) γ = val t (γ , val v γ)
      val (beta-move b t i) γ = substRefl {B = λ x → El b (γ , x)} (val t γ) i
      val (inst-var a σ v i) γ = val v γ
      val (inst-lam a b σ k i) γ v = val k (env σ γ , v)
      val (if-true b u v i) γ = val u γ
      val (if-false b u v i) γ = val v γ
      val (beta-splice t σ i) γ = val t (env σ γ)
      val (beta-fst u v i) γ = val u γ
      val (beta-snd u v i) γ = val v γ

    execute : ∀ {Γ x a} → Cmd Γ x a → (γ : Env Γ) → P.Program (λ w → El a (γ , w)) (val-key x γ)
    execute (done t) γ = P.ret (val t γ)
    execute (branch b l r) γ with lower (val b γ)
    ... | true = execute l γ
    ... | false = execute r γ
    execute (call q permit route k) γ = P.call
      (val-key q γ , val permit γ , (λ v → val-key route (γ , v)))
      (λ v → execute k (γ , v))
    execute (branch-true l r i) γ = execute l γ
    execute (branch-false l r i) γ = execute r γ
