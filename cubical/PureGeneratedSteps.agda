{-# OPTIONS --cubical --safe --guardedness #-}
module PureGeneratedSteps where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; _≤_; zero-≤; ≤-trans; suc-≤-suc; <-wellfounded)
open import Cubical.Induction.WellFounded using (Acc; acc)
import DependentSyntax
import PureForwardSteps
import PureSourceErasure
import PureWeakNormalization as W

-- Construct a typed primitive step by giving it in every relation closed
-- under the forward rules. Models at the source universe can recover the
-- original Conv or interpret this same derivation in raw reduction syntax.
module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureForwardSteps.Forward X F using (forward)
  open PureSourceErasure.At X F using (erase; eraseSub)
  private variable D E G : Type ℓ

  Rel : (j : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc j))
  Rel j = (G : Type ℓ) → {A : Fam G} {u v : Section A} → Tm G A u → Tm G A v → Type j

  record Laws {j : Level} (R : Rel j) : Type (ℓ-max (ℓ-suc ℓ) j) where
    field
      law-betaTrue : {B : Fam (Σ G (λ _ → Flag))}
                   {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                   (motive : Ty (Σ G (λ _ → Flag)) B)
                   (yes : Tm G (λ g → B (g , lift true)) t)
                   (no : Tm G (λ g → B (g , lift false)) f) →
                   R G (ifT motive trueT yes no) yes
      law-betaFalse : {B : Fam (Σ G (λ _ → Flag))}
                   {t : (g : G) → B (g , lift true)} {f : (g : G) → B (g , lift false)}
                   (motive : Ty (Σ G (λ _ → Flag)) B)
                   (yes : Tm G (λ g → B (g , lift true)) t)
                   (no : Tm G (λ g → B (g , lift false)) f) →
                   R G (ifT motive falseT yes no) no
      law-betaPi : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {b : Section B}
                  (aT : Ty G A) (body : Tm (Σ G A) B b) (arg : Tm G A u) →
                  R G (app {B = B} (lam aT body) arg) (inst body (sub1 arg))
      law-betaFst : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                  (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                  R G (first {B = B} (pair bT a b)) a
      law-betaSnd : {A : Fam G} {B : Fam (Σ G A)} {u : Section A} {v : (g : G) → B (g , u g)}
                  (bT : Ty (Σ G A) B) (a : Tm G A u) (b : Tm G (λ g → B (g , u g)) v) →
                  R G (second {B = B} (pair bT a b)) b
      law-betaBox : {A : Fam D} {t : Section A} {s : G → D}
                  (Γ : Con D) (body : Tm D A t) (σ : Sub G D s) →
                  R G (splice (box Γ body) σ) (inst body σ)
      law-betaCoe : {A : Fam G} {B : Fam (Σ G A)} {a : Section A} {b : (g : G) → B (g , a g)}
                  (bT : Ty (Σ G A) B) (x : Tm G A a) (v : Tm G (λ g → B (g , a g)) b) →
                  R G (coe bT (pathRefl x) v) v
      law-instId : {A : Fam G} {a : Section A} (t : Tm G A a) → R G (inst t ident) t
      law-instComp : {A : Fam E} {a : Section A} {r : D → E} {s : G → D}
                   (t : Tm E A a) (ρ : Sub D E r) (σ : Sub G D s) →
                   R G (inst (inst t ρ) σ) (inst t (after ρ σ))
      law-instTop : {A : Fam D} {s : G → D} {u : (g : G) → A (s g)} (σ : Sub G D s)
                  (a : Tm G (λ g → A (s g)) u) → R G (inst (top {A = A}) (cons σ a)) a
      law-instLam : {A : Fam D} {B : Fam (Σ D A)} {s : G → D} {v : Section B}
                  (aT : Ty D A) (body : Tm (Σ D A) B v) (σ : Sub G D s) →
                  R G (inst (lam aT body) σ)
                         (lam (tyInst aT σ) (inst body (liftSub {A = A} σ)))
      law-reindex : {A : Fam D} {u v : Section A} {a : Tm D A u} {b : Tm D A v}
                    {s : G → D} (σ : Sub G D s) → R D a b → R G (inst a σ) (inst b σ)

  open Laws
  Generated : Rel (ℓ-suc (ℓ-suc ℓ))
  Generated G a b = (R : Rel (ℓ-suc ℓ)) → Laws R → R G a b

  generate : Laws Generated
  law-betaTrue generate m t f R mth = law-betaTrue mth m t f
  law-betaFalse generate m t f R mth = law-betaFalse mth m t f
  law-betaPi generate aT b a R mth = law-betaPi mth aT b a
  law-betaFst generate bT a b R mth = law-betaFst mth bT a b
  law-betaSnd generate bT a b R mth = law-betaSnd mth bT a b
  law-betaBox generate Γ b σ R mth = law-betaBox mth Γ b σ
  law-betaCoe generate bT x v R mth = law-betaCoe mth bT x v
  law-instId generate t R mth = law-instId mth t
  law-instComp generate t ρ σ R mth = law-instComp mth t ρ σ
  law-instTop generate σ a R mth = law-instTop mth σ a
  law-instLam generate aT b σ R mth = law-instLam mth aT b σ
  law-reindex generate σ h R m = law-reindex m σ (h R m)

  Old : Rel (ℓ-suc ℓ)
  Old G a b = Σ[ e ∈ Conv G a b ] (forward e ≡ true)

  original : Laws Old
  law-betaTrue original m t f = betaTrue m t f , refl
  law-betaFalse original m t f = betaFalse m t f , refl
  law-betaPi original aT b a = betaPi aT b a , refl
  law-betaFst original bT a b = betaFst bT a b , refl
  law-betaSnd original bT a b = betaSnd bT a b , refl
  law-betaBox original Γ b σ = betaBox Γ b σ , refl
  law-betaCoe original bT x v = betaCoe bT x v , refl
  law-instId original t = instId t , refl
  law-instComp original t ρ σ = instComp t ρ σ , refl
  law-instTop original σ a = instTop σ a , refl
  law-instLam original aT b σ = instLam aT b σ , refl
  law-reindex original σ (e , p) = reindexConv σ e , p

  Raw : Rel (ℓ-suc ℓ)
  Raw G a b = Lift {j = ℓ-suc ℓ} (W.Edge (erase a) (erase b))
  erased : Laws Raw
  law-betaTrue erased m t f = lift W.betaTrue
  law-betaFalse erased m t f = lift W.betaFalse
  law-betaPi erased aT b a = lift W.betaPi
  law-betaFst erased bT a b = lift W.betaFst
  law-betaSnd erased bT a b = lift W.betaSnd
  law-betaBox erased Γ b σ = lift W.betaBox
  law-betaCoe erased bT x v = lift W.betaCoe
  law-instId erased t = lift W.instId
  law-instComp erased t ρ σ = lift W.instComp
  law-instTop erased σ a = lift W.instTop
  law-instLam erased aT b σ = lift W.instLam
  law-reindex erased σ (lift e) = lift (W.under (eraseSub σ) e)

  derive : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
           Generated G a b → Old G a b
  derive e = e Old original

  simulate : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
             Generated G a b → erase a W.↝ erase b
  simulate e = W.offered (lower (e Raw erased))

  Typed : (G : Type ℓ) → Fam G → Type (ℓ-suc ℓ)
  Typed G A = Σ[ u ∈ Section A ] Tm G A u

  Pred : {A : Fam G} → Typed G A → Typed G A → Type (ℓ-suc (ℓ-suc ℓ))
  Pred {G = G} b a = Generated G (snd a) (snd b)

  normalization : {A : Fam G} (t : Typed G A) → Acc Pred t
  normalization {G = G} {A = A} t = go t (<-wellfounded (W.weight (erase (snd t))))
    where
    go : (t : Typed G A) → Acc _<_ (W.weight (erase (snd t))) → Acc Pred t
    go t (acc recur) = acc (λ u p →
      go u (recur (W.weight (erase (snd u)))
         (W.decreases {erase (snd t)} {erase (snd u)} (simulate p))))

  data Steps {G : Type ℓ} {A : Fam G} :
             {u v : Section A} → Tm G A u → Tm G A v → Type (ℓ-suc (ℓ-suc ℓ)) where
    done : {u : Section A} {a : Tm G A u} → Steps a a
    step : {u v w : Section A} {a : Tm G A u} {b : Tm G A v} {c : Tm G A w} →
           Generated G a b → Steps b c → Steps a c

  module OldSteps = PureForwardSteps.Forward X F
  old-trace : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
              Steps a b → OldSteps.Steps a b
  old-trace done = OldSteps.done
  old-trace (step e es) = OldSteps.step (fst (derive e)) (snd (derive e)) (old-trace es)

  length : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} → Steps a b → ℕ
  length done = zero
  length (step _ es) = suc (length es)

  length-bound : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
                 (p : Steps a b) → length p ≤ W.weight (erase a)
  length-bound done = zero-≤
  length-bound {a = a} (step {b = mid} e es) =
    ≤-trans (suc-≤-suc (length-bound es)) (W.decreases {erase a} {erase mid} (simulate e))
