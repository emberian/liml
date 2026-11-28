{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRelations where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
import ReflectedRelationBase as B
import RelationPathOps as Paths

-- Binary, proof-relevant interpretation of the generated pure syntax.
-- The two environments and values are those of the existing model.
-- In particular, its identity and coercion computations fix the four
-- sides of the squares below; they are not quotiented away.
module Interpret {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  open O.S
  module For {m} (L R : O.Ground m) (model : O.GroundRel L R m) where
    module Left = O.Sem L
    module Right = O.Sem R
    module D = O.GroundRel model

    Flag = Lift {j = m} Bool
    FlagR : Flag → Flag → Type m
    FlagR b c = Lift {j = m} (B.Bits (lower b) (lower c))

    choose : (A C : Flag → Type m)
      (P : (b c : Flag) → FlagR b c → A b → C c → Type m)
      (b c : Flag) (d : FlagR b c)
      (u : A (lift true)) (v : C (lift true)) (s : A (lift false)) (t : C (lift false))
      → P _ _ (lift B.ttR) u v → P _ _ (lift B.ffR) s t
      → P b c d (Left.Base.caseFlag A b u s) (Right.Base.caseFlag C c v t)
    choose _ _ _ (lift .true) (lift .true) (lift B.ttR) _ _ _ _ yes no = yes
    choose _ _ _ (lift .false) (lift .false) (lift B.ffR) _ _ _ _ yes no = no

    mutual
      envR : (Γ : Con) → Left.Env Γ → Right.Env Γ → Type m
      envR empty γ δ = Unit*
      envR (names Γ) (γ , x) (δ , y) = envR Γ γ δ × D.WorldR x y
      envR (Γ ▻ a) (γ , u) (δ , v) = Σ[ e ∈ envR Γ γ δ ] El a γ δ e u v

      El : ∀ {Γ} (a : Ty Γ) (γ : Left.Env Γ) (δ : Right.Env Γ) → envR Γ γ δ →
           Left.El a γ → Right.El a δ → Type m
      El (nameᶜ Γ) γ δ e x y = D.WorldR x y
      El (bool Γ) γ δ e b c = FlagR b c
      El (reply q) γ δ e u v = D.TicketR (KeyVal q γ δ e) u v
      El (piT a b) γ δ e f g = (u : Left.El a γ) (v : Right.El a δ) (d : El a γ δ e u v)
                               → El b (γ , u) (δ , v) (e , d) (f u) (g v)
      El (sigmaT a b) γ δ e (u , s) (v , t) = Σ[ d ∈ El a γ δ e u v ]
                                                El b (γ , u) (δ , v) (e , d) s t
      El (idT a u v) γ δ e p q = PathP (λ i → El a γ δ e (p i) (q i))
                                         (Val u γ δ e) (Val v γ δ e)
      El (codeT Δ a) γ δ e f g = (u : Left.Env Δ) (v : Right.Env Δ) (d : envR Δ u v)
                    → El a u v d (Left.Base.resume f u) (Right.Base.resume g v)
      El (pullᶜ a σ) γ δ e = El a (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      El (ty-id a i) γ δ e = El a γ δ e
      El (ty-comp a σ τ i) γ δ e = El a (Left.env σ (Left.env τ γ)) (Right.env σ (Right.env τ δ))
                          (SubVal σ (Left.env τ γ) (Right.env τ δ) (SubVal τ γ δ e))
      El (pi-pull a b σ i) γ δ e f g =
        (u : Left.El a (Left.env σ γ)) (v : Right.El a (Right.env σ δ))
        (d : El a (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e) u v)
        → El b (Left.env σ γ , u) (Right.env σ δ , v) (SubVal σ γ δ e , d) (f u) (g v)
      El (project-type a σ v i) γ δ e = El a (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      El (reply-pull q σ i) γ δ e = D.TicketR (KeyVal q (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e))
      El (name-pull σ i) γ δ e = D.WorldR

      SubVal : ∀ {Γ Δ} (σ : Sub Δ Γ) (γ : Left.Env Δ) (δ : Right.Env Δ) →
                 envR Δ γ δ → envR Γ (Left.env σ γ) (Right.env σ δ)
      SubVal identᶜ γ δ e = e
      SubVal (compᶜ σ τ) γ δ e = SubVal σ (Left.env τ γ) (Right.env τ δ) (SubVal τ γ δ e)
      SubVal terminal γ δ e = tt*
      SubVal drop γ δ e = fst e
      SubVal drop-name γ δ e = fst e
      SubVal (lift-name σ) (γ , x) (δ , y) (e , d) = SubVal σ γ δ e , d
      SubVal (plug q) γ δ e = e , KeyVal q γ δ e
      SubVal (lift-sub σ a) (γ , x) (δ , y) (e , d) = SubVal σ γ δ e , d
      SubVal (single v) γ δ e = e , Val v γ δ e
      SubVal (pair-sub σ v) γ δ e = SubVal σ γ δ e , Val v γ δ e
      SubVal (sub-idˡ σ i) γ δ e = SubVal σ γ δ e
      SubVal (sub-idʳ σ i) γ δ e = SubVal σ γ δ e
      SubVal (sub-assoc σ τ υ i) γ δ e =
        SubVal σ (Left.env τ (Left.env υ γ)) (Right.env τ (Right.env υ δ))
          (SubVal τ (Left.env υ γ) (Right.env υ δ) (SubVal υ γ δ e))

      KeyVal : ∀ {Γ} (q : Key Γ) (γ : Left.Env Γ) (δ : Right.Env Γ) → envR Γ γ δ →
                D.WorldR (Left.val-key q γ) (Right.val-key q δ)
      KeyVal (atom a) γ δ e = D.pointR a
      KeyVal last γ δ e = snd e
      KeyVal (use u) γ δ e = Val u γ δ e
      KeyVal (atᶜ q σ) γ δ e = KeyVal q (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      KeyVal (gate x q) γ δ e = D.policyR (KeyVal x γ δ e) (KeyVal q γ δ e)
      KeyVal (equate a b h i) γ δ e = D.edgeR a b h i
      KeyVal (key-id q i) γ δ e = KeyVal q γ δ e
      KeyVal (key-comp q σ τ i) γ δ e =
        KeyVal q (Left.env σ (Left.env τ γ)) (Right.env σ (Right.env τ δ))
          (SubVal σ (Left.env τ γ) (Right.env τ δ) (SubVal τ γ δ e))
      KeyVal (last-plug q i) γ δ e = KeyVal q γ δ e
      KeyVal (use-key q i) γ δ e = KeyVal q γ δ e
      KeyVal (gate-pull x q σ i) γ δ e =
        D.policyR (KeyVal x (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e))
                  (KeyVal q (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e))
      KeyVal (last-lift σ i) γ δ e = snd e

      Val : ∀ {Γ a} (t : Tm Γ a) (γ : Left.Env Γ) (δ : Right.Env Γ) (e : envR Γ γ δ) →
              El a γ δ e (Left.val t γ) (Right.val t δ)
      Val (keyᶜ q) γ δ e = KeyVal q γ δ e
      Val var γ δ e = snd e
      Val (bit true) γ δ e = lift B.ttR
      Val (bit false) γ δ e = lift B.ffR
      Val (lam t) γ δ e u v d = Val t (γ , u) (δ , v) (e , d)
      Val (app t v) γ δ e = Val t γ δ e (Left.val v γ) (Right.val v δ) (Val v γ δ e)
      Val (pair u v) γ δ e = Val u γ δ e , Val v γ δ e
      Val (fstT t) γ δ e = fst (Val t γ δ e)
      Val (sndT t) γ δ e = snd (Val t γ δ e)
      Val (same t) γ δ e = refl
      Val (ifT b flag u v) γ δ e =
        choose (λ w → Left.El b (γ , w)) (λ w → Right.El b (δ , w))
          (λ f g d → El b (γ , f) (δ , g) (e , d))
          (Left.val flag γ) (Right.val flag δ) (Val flag γ δ e)
          (Left.val u γ) (Right.val u δ) (Left.val v γ) (Right.val v δ)
          (Val u γ δ e) (Val v γ δ e)
      Val (reverseT p) γ δ e i = Val p γ δ e (~ i)
      Val (composeT {a = a} p q) γ δ e =
        Paths.compose (El a γ δ e) (Left.val p γ) (Left.val q γ) (Right.val p δ) (Right.val q δ)
          (Val p γ δ e) (Val q γ δ e)
      Val (move {a = a} b p t) γ δ e =
        Paths.move (El a γ δ e) (λ v → Left.El b (γ , v)) (λ v → Right.El b (δ , v))
          (λ u v d → El b (γ , u) (δ , v) (e , d))
          (Left.val p γ) (Right.val p δ) (Val p γ δ e)
          (Left.val t γ) (Right.val t δ) (Val t γ δ e)
      Val (move-square {a = a} b h t) γ δ e =
        Paths.move-square (El a γ δ e) (λ v → Left.El b (γ , v)) (λ v → Right.El b (δ , v))
          (λ u v d → El b (γ , u) (δ , v) (e , d))
          (Left.val h γ) (Right.val h δ) (Val h γ δ e)
          (Left.val t γ) (Right.val t δ) (Val t γ δ e)
      Val (box Δ t) γ δ e = Val t
      Val (splice t σ) γ δ e = Val t γ δ e (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      Val (inst t σ) γ δ e = Val t (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      Val (key-use t i) γ δ e = Val t γ δ e
      Val (tm-id t i) γ δ e = Val t γ δ e
      Val (tm-comp t σ τ i) γ δ e = Val t (Left.env σ (Left.env τ γ)) (Right.env σ (Right.env τ δ))
                          (SubVal σ (Left.env τ γ) (Right.env τ δ) (SubVal τ γ δ e))
      Val (beta t v i) γ δ e = Val t (γ , Left.val v γ) (δ , Right.val v δ) (e , Val v γ δ e)
      Val (beta-move {a = a} {u = u} b t i) γ δ e =
        Paths.move-refl (El a γ δ e) (λ v → Left.El b (γ , v)) (λ v → Right.El b (δ , v))
          (λ u v d → El b (γ , u) (δ , v) (e , d)) (Val u γ δ e)
          (Left.val t γ) (Right.val t δ) (Val t γ δ e) i
      Val (inst-var a σ v i) γ δ e = Val v γ δ e
      Val (inst-lam a b σ k i) γ δ e u v d = Val k (Left.env σ γ , u) (Right.env σ δ , v) (SubVal σ γ δ e , d)
      Val (if-true b u v i) γ δ e = Val u γ δ e
      Val (if-false b u v i) γ δ e = Val v γ δ e
      Val (beta-splice t σ i) γ δ e = Val t (Left.env σ γ) (Right.env σ δ) (SubVal σ γ δ e)
      Val (beta-fst u v i) γ δ e = Val u γ δ e
      Val (beta-snd u v i) γ δ e = Val v γ δ e

    elR : ∀ {Γ} (a : Ty Γ) {γ δ} → envR Γ γ δ → Left.El a γ → Right.El a δ → Type m
    elR a {γ} {δ} = El a γ δ
    termR : ∀ {Γ a} (t : Tm Γ a) {γ δ} (e : envR Γ γ δ) → El a γ δ e (Left.val t γ) (Right.val t δ)
    termR t {γ} {δ} = Val t γ δ
    keyR : ∀ {Γ} (q : Key Γ) {γ δ} → envR Γ γ δ → D.WorldR (Left.val-key q γ) (Right.val-key q δ)
    keyR q {γ} {δ} = KeyVal q γ δ
    subR : ∀ {Γ Δ} (σ : Sub Δ Γ) {γ δ} → envR Δ γ δ → envR Γ (Left.env σ γ) (Right.env σ δ)
    subR σ {γ} {δ} = SubVal σ γ δ
