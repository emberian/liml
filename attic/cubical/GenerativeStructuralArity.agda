{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeStructuralArity where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaFullCoherence
import GenerativeEmbedding

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module D = B.D
  module H = PureLambdaFullCoherence.Model K T
  module G = H.G

  Track : ∀ {w Γ} {ρ γ : D.Env Γ} → G.Env⁺ w ρ → G.Env⁺ w γ → B.EnvLine ρ γ → Type ℓ
  Track {w} {Γ} η ε q = ∀ {a} (v : L.Var Γ a) → PathP (λ i → G.P w a (q v i)) (η v) (ε v)

  -- Apply the environment path at each variable occurrence and compute
  -- structurally at operations. A binder keeps its argument fixed.

  rval : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ) (γ : D.Env Γ) →
    B.EnvLine (D.renEnv r δ) γ → D.eval (L.rename r t) δ ≡ D.eval t γ
  rval r (L.var v) δ γ q = q v
  rval r (L.lam t) δ γ q i x =
    rval (L.liftR r) t (D.extend δ x) (D.extend γ x) (B.under-ren r δ γ q x) i
  rval r (L.app f x) δ γ q i = rval r f δ γ q i (rval r x δ γ q i)
  rval r (L.pairT x y) δ γ q i = rval r x δ γ q i , rval r y δ γ q i
  rval r (L.firstT p) δ γ q i = fst (rval r p δ γ q i)
  rval r (L.secondT p) δ γ q i = snd (rval r p δ γ q i)

  private
    rval⁰ : ∀ {w Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
      (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.renEnv r δ) γ)
      (h : Track (λ v → η (r v)) ε q) →
      PathP (λ i → G.Local w a (rval r t δ γ q i)) (G.eval⁰ (L.rename r t) η) (G.eval⁰ t ε)
    rval⁰ r (L.var v) η ε q h i = h v i G.idH
    rval⁰ {w} r (L.lam t) {δ} {γ} η ε q h i x y =
      rval⁰ (L.liftR r) t (G.extend⁺ η y) (G.extend⁺ ε y) (B.under-ren r δ γ q x)
        (λ { L.vz → refl ; (L.vs v) → h v }) i
    rval⁰ r (L.app f x) {δ} {γ} η ε q h i =
      rval⁰ r f η ε q h i (rval r x δ γ q i)
        (λ z → rval⁰ r x (G.weaken η z) (G.weaken ε z) q (λ v j s → h v j (G.thenH z s)) i)
    rval⁰ r (L.pairT x y) η ε q h i = rval⁰ r x η ε q h i , rval⁰ r y η ε q h i
    rval⁰ r (L.firstT p) η ε q h i = fst (rval⁰ r p η ε q h i)
    rval⁰ r (L.secondT p) η ε q h i = snd (rval⁰ r p η ε q h i)

  rval⁺ : ∀ {w Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.renEnv r δ) γ)
    (h : Track (λ v → η (r v)) ε q) →
    PathP (λ i → G.P w a (rval r t δ γ q i)) (G.eval⁺ (L.rename r t) η) (G.eval⁺ t ε)
  rval⁺ r t η ε q h i z =
    rval⁰ r t (G.weaken η z) (G.weaken ε z) q (λ v j s → h v j (G.thenH z s)) i

  -- Name the arriving environment and carry its certificates along q.
  -- This compares two uses of the same supplied route, including a loop.
  rval-agrees : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ) (γ : D.Env Γ)
    (q : B.EnvLine (D.renEnv r δ) γ) →
    rval r t δ γ q ≡ D.rename-eval r t δ ∙ cong (D.eval t) (λ i v → q v i)
  rval-agrees {Δ = Δ} {a} r t δ γ q = cong (cong fst) (H.graphSet w a _ _ structured composed)
    where
    w : H.C.World
    w = Δ , δ
    η = H.context δ
    ε : G.Env⁺ w γ
    ε {b} v = subst (G.P w b) (q v) (η (r v))
    h : Track (λ v → η (r v)) ε q
    h {b} v = subst-filler (G.P w b) (q v) (η (r v))
    structured : Path (H.Graph w a)
      (D.eval (L.rename r t) δ , H.reify a (G.eval⁺ (L.rename r t) η))
      (D.eval t γ , H.reify a (G.eval⁺ t ε))
    structured i = rval r t δ γ q i , H.reify a (rval⁺ r t η ε q h i)
    route⁺ = compPathP' {B = G.P w a} (G.ren⁺ r t η)
      (λ i → G.eval⁺ t {γ = λ v → q v i} (λ v → h v i))
    composed : structured i0 ≡ structured i1
    composed i = (D.rename-eval r t δ ∙ cong (D.eval t) (λ j v → q v j)) i , H.reify a (route⁺ i)

  sval : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ) (γ : D.Env Γ) →
    B.EnvLine (D.subEnv σ δ) γ → D.eval (L.substT σ t) δ ≡ D.eval t γ
  sval σ (L.var v) δ γ q = q v
  sval σ (L.lam t) δ γ q i x =
    sval (L.liftS σ) t (D.extend δ x) (D.extend γ x) (B.under-sub σ δ γ q x) i
  sval σ (L.app f x) δ γ q i = sval σ f δ γ q i (sval σ x δ γ q i)
  sval σ (L.pairT x y) δ γ q i = sval σ x δ γ q i , sval σ y δ γ q i
  sval σ (L.firstT p) δ γ q i = fst (sval σ p δ γ q i)
  sval σ (L.secondT p) δ γ q i = snd (sval σ p δ γ q i)

  private
    sval⁰ : ∀ {w Γ Δ a} (σ : L.Sub Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
      (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.subEnv σ δ) γ)
      (h : Track (λ v → G.eval⁺ (σ v) η) ε q) →
      PathP (λ i → G.Local w a (sval σ t δ γ q i)) (G.eval⁰ (L.substT σ t) η) (G.eval⁰ t ε)
    sval⁰ σ (L.var v) η ε q h i = h v i G.idH
    sval⁰ {w} σ (L.lam t) {δ} {γ} η ε q h i x y =
      sval⁰ (L.liftS σ) t (G.extend⁺ η y) (G.extend⁺ ε y) (B.under-sub σ δ γ q x)
        (λ { L.vz → refl ; {z} (L.vs v) → compPathP' {B = G.P w z} (G.ren⁺ L.wk (σ v) (G.extend⁺ η y)) (h v) }) i
    sval⁰ σ (L.app f x) {δ} {γ} η ε q h i =
      sval⁰ σ f η ε q h i (sval σ x δ γ q i)
        (λ z → sval⁰ σ x (G.weaken η z) (G.weaken ε z) q (λ v j s → h v j (G.thenH z s)) i)
    sval⁰ σ (L.pairT x y) η ε q h i = sval⁰ σ x η ε q h i , sval⁰ σ y η ε q h i
    sval⁰ σ (L.firstT p) η ε q h i = fst (sval⁰ σ p η ε q h i)
    sval⁰ σ (L.secondT p) η ε q h i = snd (sval⁰ σ p η ε q h i)

  sval⁺ : ∀ {w Γ Δ a} (σ : L.Sub Γ Δ) (t : L.Term Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.subEnv σ δ) γ)
    (h : Track (λ v → G.eval⁺ (σ v) η) ε q) →
    PathP (λ i → G.P w a (sval σ t δ γ q i)) (G.eval⁺ (L.substT σ t) η) (G.eval⁺ t ε)
  sval⁺ σ t η ε q h i z =
    sval⁰ σ t (G.weaken η z) (G.weaken ε z) q (λ v j s → h v j (G.thenH z s)) i

  -- Name the arriving environment and carry its certificates along q.
  -- This compares two uses of the same supplied route, including a loop.
  sval-agrees : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) (t : L.Term Γ a) (δ : D.Env Δ) (γ : D.Env Γ)
    (q : B.EnvLine (D.subEnv σ δ) γ) →
    sval σ t δ γ q ≡ D.substitution σ t δ ∙ cong (D.eval t) (λ i v → q v i)
  sval-agrees {Δ = Δ} {a} σ t δ γ q = cong (cong fst) (H.graphSet w a _ _ structured composed)
    where
    w : H.C.World
    w = Δ , δ
    η = H.context δ
    ε : G.Env⁺ w γ
    ε {b} v = subst (G.P w b) (q v) (G.eval⁺ (σ v) η)
    h : Track (λ v → G.eval⁺ (σ v) η) ε q
    h {b} v = subst-filler (G.P w b) (q v) (G.eval⁺ (σ v) η)
    structured : Path (H.Graph w a)
      (D.eval (L.substT σ t) δ , H.reify a (G.eval⁺ (L.substT σ t) η))
      (D.eval t γ , H.reify a (G.eval⁺ t ε))
    structured i = sval σ t δ γ q i , H.reify a (sval⁺ σ t η ε q h i)
    route⁺ = compPathP' {B = G.P w a} (G.sub⁺ σ t η)
      (λ i → G.eval⁺ t {γ = λ v → q v i} (λ v → h v i))
    composed : structured i0 ≡ structured i1
    composed i = (D.substitution σ t δ ∙ cong (D.eval t) (λ j v → q v j)) i , H.reify a (route⁺ i)
