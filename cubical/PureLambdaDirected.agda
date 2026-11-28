{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaDirected where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import PureLambdaNormal
import PureLambdaStructure as St
open import PureLambdaSoundness using (rename-embedNe)
import PureLambdaEquations as E

private variable
  Γ Δ Θ : Ctx
  A B : Ty

-- Directed derivations contract principal redexes and expand at negative
-- types. In particular, an arbitrary expansion of a beta redex is absent.
data Step {Γ : Ctx} : ∀ {A} → Term Γ A → Term Γ A → Type where
  stay : {t : Term Γ A} → Step t t
  chain : {t u v : Term Γ A} → Step t u → Step u v → Step t v
  lamS : {t u : Term (Γ ▻ A) B} → Step t u → Step (lam t) (lam u)
  appS : {f g : Term Γ (A ⇒ B)} {a b : Term Γ A} → Step f g → Step a b → Step (app f a) (app g b)
  pairS : {a a′ : Term Γ A} {b b′ : Term Γ B} → Step a a′ → Step b b′ → Step (pairT a b) (pairT a′ b′)
  firstS : {p q : Term Γ (A ⊗ B)} → Step p q → Step (firstT p) (firstT q)
  secondS : {p q : Term Γ (A ⊗ B)} → Step p q → Step (secondT p) (secondT q)
  betaS : (b : Term (Γ ▻ A) B) (x : Term Γ A) → Step (app (lam b) x) (substT (single x) b)
  etaS : (f : Term Γ (A ⇒ B)) → Step f (lam (app (rename wk f) (var vz)))
  fstBetaS : (a : Term Γ A) (b : Term Γ B) → Step (firstT (pairT a b)) a
  sndBetaS : (a : Term Γ A) (b : Term Γ B) → Step (secondT (pairT a b)) b
  pairEtaS : (p : Term Γ (A ⊗ B)) → Step p (pairT (firstT p) (secondT p))

equation : {t u : Term Γ A} → Step t u → t ≈ u
equation stay = eq-refl
equation (chain s d) = eq-trans (equation s) (equation d)
equation (lamS s) = eq-lam (equation s)
equation (appS s d) = eq-app (equation s) (equation d)
equation (pairS s d) = eq-pair (equation s) (equation d)
equation (firstS s) = eq-first (equation s)
equation (secondS s) = eq-second (equation s)
equation (betaS b x) = eq-beta b x
equation (etaS f) = eq-eta f
equation (fstBetaS a b) = eq-beta-first a b
equation (sndBetaS a b) = eq-beta-second a b
equation (pairEtaS p) = eq-eta-pair p

path : {t u : Term Γ A} → t ≡ u → Step t u
path {t = t} p = subst (Step t) p stay

rename-step : (r : Ren Γ Δ) {t u : Term Γ A} → Step t u → Step (rename r t) (rename r u)
rename-step r stay = stay
rename-step r (chain p q) = chain (rename-step r p) (rename-step r q)
rename-step r (lamS p) = lamS (rename-step (liftR r) p)
rename-step r (appS p q) = appS (rename-step r p) (rename-step r q)
rename-step r (pairS p q) = pairS (rename-step r p) (rename-step r q)
rename-step r (firstS p) = firstS (rename-step r p)
rename-step r (secondS p) = secondS (rename-step r p)
rename-step r (betaS b x) = chain (betaS (rename (liftR r) b) (rename r x)) (path (St.ren-beta r x b))
rename-step r (etaS f) = chain (etaS (rename r f)) (lamS (appS (path (sym (St.wk-natural r f))) stay))
rename-step r (fstBetaS a b) = fstBetaS (rename r a) (rename r b)
rename-step r (sndBetaS a b) = sndBetaS (rename r a) (rename r b)
rename-step r (pairEtaS p) = pairEtaS (rename r p)

-- A value at higher arity must normalize on every future realized
-- argument. All reductions of the source into this relation point forward.
Reach : ∀ {Γ} (A : Ty) → Term Γ A → Val Γ A → Type
Reach key t n = Step t (embedNe n)
Reach ticket t n = Step t (embedNe n)
Reach {Γ} (A ⇒ B) t f = ∀ {Δ} (r : Ren Γ Δ) (a : Term Δ A) {v : Val Δ A} →
  Reach A a v → Reach B (app (rename r t) a) (f r v)
Reach (A ⊗ B) t p = Reach A (firstT t) (fst p) × Reach B (secondT t) (snd p)

prefix : ∀ {Γ} (A : Ty) {t u : Term Γ A} {v : Val Γ A} → Step t u → Reach A u v → Reach A t v
prefix key = chain
prefix ticket = chain
prefix (A ⇒ B) s h r a z = prefix B (appS (rename-step r s) stay) (h r a z)
prefix (A ⊗ B) s h = prefix A (firstS s) (fst h) , prefix B (secondS s) (snd h)

weak : ∀ {Γ Δ} (A : Ty) (r : Ren Γ Δ) {t : Term Γ A} {v : Val Γ A} →
  Reach A t v → Reach A (rename r t) (renV {A = A} r v)
weak key r {v = n} h = chain (rename-step r h) (path (rename-embedNe r n))
weak ticket r {v = n} h = chain (rename-step r h) (path (rename-embedNe r n))
weak (A ⇒ B) r {t = f} h s a z = prefix B (appS (path (St.rename-comp r s f)) stay) (h (thenR r s) a z)
weak (A ⊗ B) r h = weak A r (fst h) , weak B r (snd h)

mutual
  neutral : ∀ {Γ} (a : Ty) (n : Ne Γ a) → Reach a (embedNe n) (reflect n)
  neutral key n = stay
  neutral ticket n = stay
  neutral (A ⇒ B) n r a {v} h = prefix B
    (appS (path (rename-embedNe r n)) (read A a v h))
    (neutral B (renNe r n · quoteV {A = A} v))
  neutral (A ⊗ B) n = neutral A (firstN n) , neutral B (secondN n)

  read : ∀ {Γ} (A : Ty) (t : Term Γ A) (v : Val Γ A) → Reach A t v → Step t (embed (quoteV {A = A} v))
  read key t v h = h
  read ticket t v h = h
  read (A ⇒ B) t v h = chain (etaS t) (lamS (read B (app (rename wk t) (var vz)) _
    (h wk (var vz) (neutral A (head vz)))))
  read (A ⊗ B) t v h = chain (pairEtaS t)
    (pairS (read A (firstT t) (fst v) (fst h)) (read B (secondT t) (snd v) (snd h)))

Realizes : ∀ {Γ Δ} → Sub Γ Δ → Env Γ Δ → Type
Realizes {Γ} σ η = ∀ {A} (i : Var Γ A) → Reach A (σ i) (η i)

under : ∀ {Γ Δ Θ A} {σ : Sub Γ Δ} {η : Env Γ Δ}
  (r : Ren Δ Θ) {a : Term Θ A} {v : Val Θ A} → Realizes σ η → Reach A a v →
  Realizes (extendS (λ i → rename r (σ i)) a) (extend (weakenEnv r η) v)
under r h u vz = u
under r h u {A} (vs v) = weak A r (h v)

fundamental : ∀ {Γ Δ A} (t : Term Γ A) {σ : Sub Γ Δ} {η : Env Γ Δ} →
  Realizes σ η → Reach A (substT σ t) (eval t η)
fundamental (var v) h = h v
fundamental (lam {A} {B} b) {σ} {η} h r a {v} ha = prefix B
  (chain (betaS (rename (liftR r) (substT (liftS σ) b)) a) (path (St.mixed-beta σ r a b)))
  (fundamental b {σ = extendS (λ i → rename r (σ i)) a} {η = extend (weakenEnv r η) v}
    (under {σ = σ} {η = η} r {a = a} {v = v} h ha))
fundamental (app {A} {B} f a) {σ} {η} h = prefix B
  (appS (path (sym (St.rename-id (substT σ f)))) stay)
  (fundamental f {σ = σ} {η = η} h idR (substT σ a) {v = eval a η} (fundamental a {σ = σ} {η = η} h))
fundamental (pairT {A} {B} a b) {σ} {η} h =
  prefix A (fstBetaS (substT σ a) (substT σ b)) (fundamental a {σ = σ} {η = η} h) ,
  prefix B (sndBetaS (substT σ a) (substT σ b)) (fundamental b {σ = σ} {η = η} h)
fundamental (firstT p) {σ} {η} h = fst (fundamental p {σ = σ} {η = η} h)
fundamental (secondT p) {σ} {η} h = snd (fundamental p {σ = σ} {η = η} h)

normalize : (t : Term Γ A) → Step t (embed (nf t))
normalize {A = A} t = chain (path (sym (St.subst-id t)))
  (read A (substT idS t) (eval t fresh)
    (fundamental t {σ = idS} {η = fresh} (λ {C} i → neutral C (head i))))

-- Even an equation which used symmetry can be realized by joining its
-- endpoints at a single normal term by forward derivations.
join : {t u : Term Γ A} → t ≈ u →
  Σ[ n ∈ Nf Γ A ] (Step t (embed n) × Step u (embed n))
join {t = t} {u} e = nf u , chain (normalize t) (path (cong embed (E.nf-invariant e))) , normalize u
