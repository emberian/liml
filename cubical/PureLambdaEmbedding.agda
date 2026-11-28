{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaEmbedding where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (fiber; _≃_; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
import FiberGrowth
import DependentSyntax
import ResidentLanguage
import PureLambdaNormal as L
import PureLambdaSoundness as N

-- Every ambient cut k carries its own type of tickets. An open function may
-- consume, return or capture values in F k at any simple type, including
-- higher-order types. The ground signature never supplies an inhabitant.
module AtCut {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module D = DependentSyntax.Language X F

  At : L.Ty → X → Type ℓ
  At L.key _ = X
  At L.ticket k = F k
  At (A L.⇒ B) k = At A k → At B k
  At (A L.⊗ B) k = At A k × At B k

  world : L.Ctx → Σ[ G ∈ Type ℓ ] (G → X)
  world L.∅ = D.One , snd
  world (Γ L.▻ A) =
    (Σ[ g ∈ fst (world Γ) ] At A (snd (world Γ) g)) ,
    (λ z → snd (world Γ) (fst z))

  World : L.Ctx → Type ℓ
  World = λ Γ → fst (world Γ)
  cut : (Γ : L.Ctx) → World Γ → X
  cut = λ Γ → snd (world Γ)

  cutTerm : (Γ : L.Ctx) → D.Tm (World Γ) (λ _ → X) (cut Γ)
  cutTerm L.∅ = D.top
  cutTerm (Γ L.▻ A) = D.inst (cutTerm Γ) D.wk

  -- Interpretation as a resident type derivation under any cut term.
  typeAt : {G : Type ℓ} {k : G → X} → D.Tm G (λ _ → X) k →
           (A : L.Ty) → D.Ty G (λ g → At A (k g))
  typeAt t L.key = D.name
  typeAt t L.ticket = D.evidence t
  typeAt {k = k} t (A L.⇒ B) =
    D.piT {A = λ g → At A (k g)} {B = λ z → At B (k (fst z))}
      (typeAt t A) (typeAt (D.inst t D.wk) B)
  typeAt {k = k} t (A L.⊗ B) =
    D.sigmaT {A = λ g → At A (k g)} {B = λ z → At B (k (fst z))}
      (typeAt t A) (typeAt (D.inst t D.wk) B)

  context : (Γ : L.Ctx) → D.Con (World Γ)
  context L.∅ = D.extend D.empty D.name
  context (Γ L.▻ A) = D.extend (context Γ) (typeAt (cutTerm Γ) A)

  lookup : {Γ : L.Ctx} {A : L.Ty} → L.Var Γ A →
           (g : World Γ) → At A (cut Γ g)
  lookup L.vz z = snd z
  lookup (L.vs v) z = lookup v (fst z)

  variableTerm : {Γ : L.Ctx} {A : L.Ty} → (v : L.Var Γ A) →
    D.Tm (World Γ) (λ g → At A (cut Γ g)) (lookup v)
  variableTerm L.vz = D.top
  variableTerm (L.vs v) = D.inst (variableTerm v) D.wk

  run : {Γ : L.Ctx} {A : L.Ty} → L.Term Γ A → (g : World Γ) → At A (cut Γ g)
  run (L.var v) g = lookup v g
  run (L.lam t) g a = run t (g , a)
  run (L.app f t) g = run f g (run t g)
  run (L.pairT u v) g = run u g , run v g
  run (L.firstT t) g = fst (run t g)
  run (L.secondT t) g = snd (run t g)

  resident : {Γ : L.Ctx} {A : L.Ty} → (t : L.Term Γ A) →
    D.Tm (World Γ) (λ g → At A (cut Γ g)) (run t)
  resident (L.var v) = variableTerm v
  resident {Γ} (L.lam {A} {B} t) =
    D.lam {A = λ g → At A (cut Γ g)} {B = λ g → At B (cut Γ (fst g))}
      (typeAt (cutTerm Γ) A) (resident t)
  resident {Γ} (L.app {A} {B} f u) =
    D.app {A = λ g → At A (cut Γ g)} {B = λ g → At B (cut Γ (fst g))}
      (resident f) (resident u)
  resident {Γ} (L.pairT {A} {B} u v) =
    D.pair {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))}
      (typeAt (D.inst (cutTerm Γ) D.wk) B) (resident u) (resident v)
  resident {Γ} (L.firstT {A} {B} t) =
    D.first {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))} (resident t)
  resident {Γ} (L.secondT {A} {B} t) =
    D.second {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))} (resident t)

  -- A redex compiles to the actual betaPi equation. Its right side is an
  -- explicit telescope substitution, as required by the resident calculus.
  application-beta : {Γ : L.Ctx} {A B : L.Ty}
    (body : L.Term (Γ L.▻ A) B) (u : L.Term Γ A) →
    D.Conv (World Γ) (resident (L.app (L.lam body) u))
      (D.inst (resident body) (D.sub1 (resident u)))
  application-beta {Γ} {A} {B} body u =
    D.betaPi {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))}
      (typeAt (cutTerm Γ) A) (resident body) (resident u)

  first-beta : ∀ {Γ A B} (u : L.Term Γ A) (v : L.Term Γ B) →
    D.Conv (World Γ) (resident (L.firstT (L.pairT u v))) (resident u)
  first-beta {Γ} {A} {B} u v =
    D.betaFst {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))}
      (typeAt (D.inst (cutTerm Γ) D.wk) B) (resident u) (resident v)

  second-beta : ∀ {Γ A B} (u : L.Term Γ A) (v : L.Term Γ B) →
    D.Conv (World Γ) (resident (L.secondT (L.pairT u v))) (resident v)
  second-beta {Γ} {A} {B} u v =
    D.betaSnd {A = λ g → At A (cut Γ g)} {B = λ z → At B (cut Γ (fst z))}
      (typeAt (D.inst (cutTerm Γ) D.wk) B) (resident u) (resident v)

  -- A valuation fixes the outer cut but ranges over all inhabitants of its
  -- fiber. This permits substitution beneath binders of arbitrary order.
  Valuation : L.Ctx → X → Type ℓ
  Valuation Γ k = ∀ {A} → L.Var Γ A → At A k

  extend : ∀ {Γ A k} → Valuation Γ k → At A k → Valuation (Γ L.▻ A) k
  extend γ a L.vz = a
  extend γ a (L.vs v) = γ v

  interp : ∀ {Γ A k} → L.Term Γ A → Valuation Γ k → At A k
  interp (L.var v) γ = γ v
  interp (L.lam b) γ a = interp b (extend γ a)
  interp (L.app f t) γ = interp f γ (interp t γ)
  interp (L.pairT u v) γ = interp u γ , interp v γ
  interp (L.firstT t) γ = fst (interp t γ)
  interp (L.secondT t) γ = snd (interp t γ)

  rename-semantics : ∀ {Γ Δ A k} (r : L.Ren Γ Δ) (t : L.Term Γ A)
    (γ : Valuation Γ k) (δ : Valuation Δ k)
    (h : ∀ {B} (v : L.Var Γ B) → γ v ≡ δ (r v)) →
    interp t γ ≡ interp (L.rename r t) δ
  rename-semantics r (L.var v) γ δ h = h v
  rename-semantics r (L.lam b) γ δ h = funExt λ a →
    rename-semantics (L.liftR r) b (extend γ a) (extend δ a)
      λ { L.vz → refl ; (L.vs v) → h v }
  rename-semantics r (L.app f t) γ δ h i =
    rename-semantics r f γ δ h i (rename-semantics r t γ δ h i)
  rename-semantics r (L.pairT u v) γ δ h i =
    rename-semantics r u γ δ h i , rename-semantics r v γ δ h i
  rename-semantics r (L.firstT t) γ δ h = cong fst (rename-semantics r t γ δ h)
  rename-semantics r (L.secondT t) γ δ h = cong snd (rename-semantics r t γ δ h)

  substitution-semantics : ∀ {Γ Δ A k} (θ : L.Sub Γ Δ) (t : L.Term Γ A)
    (γ : Valuation Γ k) (δ : Valuation Δ k)
    (h : ∀ {B} (v : L.Var Γ B) → γ v ≡ interp (θ v) δ) →
    interp t γ ≡ interp (L.substT θ t) δ
  substitution-semantics θ (L.var v) γ δ h = h v
  substitution-semantics θ (L.lam b) γ δ h = funExt λ a →
    substitution-semantics (L.liftS θ) b (extend γ a) (extend δ a) λ
      { L.vz → refl
      ; (L.vs v) → h v ∙ rename-semantics L.wk (θ v) δ (extend δ a) (λ w → refl) }
  substitution-semantics θ (L.app f t) γ δ h i =
    substitution-semantics θ f γ δ h i (substitution-semantics θ t γ δ h i)
  substitution-semantics θ (L.pairT u v) γ δ h i =
    substitution-semantics θ u γ δ h i , substitution-semantics θ v γ δ h i
  substitution-semantics θ (L.firstT t) γ δ h = cong fst (substitution-semantics θ t γ δ h)
  substitution-semantics θ (L.secondT t) γ δ h = cong snd (substitution-semantics θ t γ δ h)

  respect : ∀ {Γ A k} {t u : L.Term Γ A} → t L.≈ u →
    (γ : Valuation Γ k) → interp t γ ≡ interp u γ
  respect L.eq-refl γ = refl
  respect (L.eq-sym p) γ = sym (respect p γ)
  respect (L.eq-trans p q) γ = respect p γ ∙ respect q γ
  respect (L.eq-lam p) γ = funExt λ a → respect p (extend γ a)
  respect (L.eq-app p q) γ i = respect p γ i (respect q γ i)
  respect (L.eq-pair p q) γ i = respect p γ i , respect q γ i
  respect (L.eq-first p) γ = cong fst (respect p γ)
  respect (L.eq-second p) γ = cong snd (respect p γ)
  respect (L.eq-beta-first u v) γ = refl
  respect (L.eq-beta-second u v) γ = refl
  respect (L.eq-eta-pair t) γ = refl
  respect (L.eq-beta b t) γ =
    substitution-semantics (L.single t) b (extend γ (interp t γ)) γ
      λ { L.vz → refl ; (L.vs v) → refl }
  respect (L.eq-eta f) γ = funExt λ a →
    cong (λ u → u a) (rename-semantics L.wk f γ (extend γ a) (λ v → refl))

  valuation-run : ∀ {Γ A} (t : L.Term Γ A) (g : World Γ)
    (γ : Valuation Γ (cut Γ g)) (h : ∀ {B} (v : L.Var Γ B) → γ v ≡ lookup v g) →
    interp t γ ≡ run t g
  valuation-run (L.var v) g γ h = h v
  valuation-run (L.lam b) g γ h = funExt λ a →
    valuation-run b (g , a) (extend γ a) λ { L.vz → refl ; (L.vs v) → h v }
  valuation-run (L.app f t) g γ h i = valuation-run f g γ h i (valuation-run t g γ h i)
  valuation-run (L.pairT u v) g γ h i = valuation-run u g γ h i , valuation-run v g γ h i
  valuation-run (L.firstT t) g γ h = cong fst (valuation-run t g γ h)
  valuation-run (L.secondT t) g γ h = cong snd (valuation-run t g γ h)

  -- The entire generated congruence acts on the meanings of actual
  -- compiled terms. Eta uses function extensionality in this interpretation.
  resident-conversion : ∀ {Γ A} {t u : L.Term Γ A} → t L.≈ u → (g : World Γ) →
    D.meaning (resident t) g ≡ D.meaning (resident u) g
  resident-conversion {t = t} {u} e g =
    sym (valuation-run t g (λ v → lookup v g) (λ _ → refl)) ∙
    respect e (λ v → lookup v g) ∙ valuation-run u g (λ v → lookup v g) (λ _ → refl)

  -- Both directions of the square are observable. The horizontal dimension
  -- follows the supplied path in the entire telescope; its projection is the
  -- actual clock path. The vertical dimension evaluates the same equation.
  conversion-square : ∀ {Γ A} {t u : L.Term Γ A} (e : t L.≈ u)
    {g h : World Γ} (p : g ≡ h) →
    PathP (λ i → D.meaning (resident t) (p i) ≡ D.meaning (resident u) (p i))
      (resident-conversion e g) (resident-conversion e h)
  conversion-square e p i = resident-conversion e (p i)

  module M = ResidentLanguage.Machine X F (λ _ requested → requested)

  -- A warrant is evidence for the computed request key. The continuation
  -- accepts a fresh answer, changes its clock to the requested cut, and
  -- returns the answer there. Warrant and answer can be distinct elements.
  Warranted : ∀ {Γ} → L.Term Γ L.key → Type ℓ
  Warranted {Γ} q = Σ[ g ∈ World Γ ] F (run q g)

  capture : ∀ {Γ} (q : L.Term Γ L.key) →
    M.Image (D.extend (context Γ) (D.evidence (resident q))) F
  capture {Γ} q =
    M.archive (λ z → cut Γ (fst z)) (D.inst (cutTerm Γ) D.wk)
      (D.evidence D.top)
      (M.demand (D.inst (resident q) D.wk) D.top
        (D.inst (D.inst (resident q) D.wk) D.wk) (M.finish D.top))

  -- On a moving ambient telescope and a conversion, both key endpoints are
  -- sections of X. The specified diagonal traverses conversion at each point
  -- of the given clock path, so its choice needs no path-uniqueness axiom.
  moving-key : ∀ {Γ} {q q′ : L.Term Γ L.key} (e : q L.≈ q′)
    {g h : World Γ} (p : g ≡ h) → run q g ≡ run q′ h
  moving-key e p i = resident-conversion e (p i) i

  -- Every supplied dependent path of warrants lifts to a path of protocols.
  -- In its ith command the answer fiber is F (moving-key e p i). Each route
  -- and its continuation are constructed in that fiber.
  capture-conversion : ∀ {Γ} {q q′ : L.Term Γ L.key} (e : q L.≈ q′)
    {g h : World Γ} (p : g ≡ h) {w : F (run q g)} {w′ : F (run q′ h)} →
    PathP (λ i → F (moving-key e p i)) w w′ →
    PathP (λ i → M.P.Program F (cut Γ (p i)))
      (M.denote (M.body (capture q)) (g , w))
      (M.denote (M.body (capture q′)) (h , w′))
  capture-conversion e p w i =
    M.P.call (moving-key e p i , w i , (λ _ → moving-key e p i)) (λ a → M.P.ret a)

  -- Transport constructs the new warrant exactly when the endpoint warrant
  -- hasn't been supplied. Choosing the old warrant also as a reply is never
  -- required: any reply at the new key is accepted in the corresponding run.
  migrate-warrant : ∀ {Γ} {q q′ : L.Term Γ L.key} (e : q L.≈ q′)
    {g h : World Γ} (p : g ≡ h) → F (run q g) → F (run q′ h)
  migrate-warrant e p w = subst F (moving-key e p) w

  capture-migrate : ∀ {Γ} {q q′ : L.Term Γ L.key} (e : q L.≈ q′)
    {g h : World Γ} (p : g ≡ h) (w : F (run q g)) →
    PathP (λ i → M.P.Program F (cut Γ (p i)))
      (M.denote (M.body (capture q)) (g , w))
      (M.denote (M.body (capture q′)) (h , migrate-warrant e p w))
  capture-migrate e p w =
    capture-conversion e p (toPathP {A = λ i → F (moving-key e p i)} refl)

  resident-normalizes : ∀ {Γ A} (t : L.Term Γ A) (g : World Γ) →
    D.meaning (resident t) g ≡ D.meaning (resident (L.embed (L.nf t))) g
  resident-normalizes t = resident-conversion (N.normalizes t)

  -- Readback can be installed directly in a captured image whose source and
  -- target telescopes lie at different points on a supplied path.
  normalize-capture : ∀ {Γ} (q : L.Term Γ L.key)
    {g h : World Γ} (p : g ≡ h) (w : F (run q g)) →
    PathP (λ i → M.P.Program F (cut Γ (p i)))
      (M.denote (M.body (capture q)) (g , w))
      (M.denote (M.body (capture (L.embed (L.nf q))))
        (h , migrate-warrant (N.normalizes q) p w))
  normalize-capture q = capture-migrate (N.normalizes q)

  -- For a reply-dependent clock route, the space of *all* ways to continue
  -- dispatching after a pushout growth has an exact description. A normal
  -- form supplies the saved cases. A new dispatcher supplies a route on each
  -- fresh case and a path of clock values on each identified boundary case.
  module GrownRoute {n b : Level} {Γ : L.Ctx} (g : World Γ)
    {Fresh : Type n} {Boundary : Type b}
    (old : Boundary → F (cut Γ g)) (fresh : Boundary → Fresh)
    (route : L.Term Γ (L.ticket L.⇒ L.key)) where
    module G = FiberGrowth.Growth old fresh (λ _ → X)

    source canonical : G.Saved
    source = D.meaning (resident route) g
    canonical = D.meaning (resident (L.embed (L.nf route))) g

    exact-obligations : fiber G.restrict source ≃ G.Residual canonical
    exact-obligations = G.growth-obligations source ∙ₑ
      pathToEquiv (cong G.Residual (resident-normalizes route g))

    reconstruct-route : G.Residual canonical → G.Section
    reconstruct-route = G.extend canonical

    reconstructed-agrees : (d : G.Residual canonical) →
      G.restrict (reconstruct-route d) ≡ source
    reconstructed-agrees _ = sym (resident-normalizes route g)

-- A growing fiber generally supplies a map, not an equivalence. A higher-
-- order value relates to a proposed extension when related arguments produce
-- related results. This works through negative and positive occurrences of
-- tickets without supplying a retraction on fresh tickets.
module Growing {ℓ : Level} (X : Type ℓ) (F F′ : X → Type ℓ)
               (include : (k : X) → F k → F′ k) where
  module Old = AtCut X F
  module New = AtCut X F′

  Rel : (A : L.Ty) (k : X) → Old.At A k → New.At A k → Type ℓ
  Rel L.key k a b = a ≡ b
  Rel L.ticket k a b = include k a ≡ b
  Rel (A L.⇒ B) k f f′ = ∀ a a′ → Rel A k a a′ → Rel B k (f a) (f′ a′)
  Rel (A L.⊗ B) k p q = Rel A k (fst p) (fst q) × Rel B k (snd p) (snd q)

  lift-program : ∀ {Γ A k} (t : L.Term Γ A)
    (γ : Old.Valuation Γ k) (δ : New.Valuation Γ k) →
    (∀ {B} (v : L.Var Γ B) → Rel B k (γ v) (δ v)) →
    Rel A k (Old.interp t γ) (New.interp t δ)
  lift-program (L.var v) γ δ h = h v
  lift-program (L.lam b) γ δ h a a′ r =
    lift-program b (Old.extend γ a) (New.extend δ a′)
      λ { L.vz → r ; (L.vs v) → h v }
  lift-program (L.app f a) γ δ h =
    lift-program f γ δ h (Old.interp a γ) (New.interp a δ) (lift-program a γ δ h)
  lift-program (L.pairT u v) γ δ h = lift-program u γ δ h , lift-program v γ δ h
  lift-program (L.firstT t) γ δ h = fst (lift-program t γ δ h)
  lift-program (L.secondT t) γ δ h = snd (lift-program t γ δ h)

  -- Growth and conversion may occur on the same step. On key results this
  -- yields equality, on tickets it gives equality after inclusion, and on
  -- functions it constrains precisely the related calls.
  lift-conversion : ∀ {Γ A k} {t u : L.Term Γ A} (e : t L.≈ u)
    (γ : Old.Valuation Γ k) (δ : New.Valuation Γ k) →
    (∀ {B} (v : L.Var Γ B) → Rel B k (γ v) (δ v)) →
    Rel A k (Old.interp t γ) (New.interp u δ)
  lift-conversion {A = A} {k} {t} e γ δ h =
    subst (Rel A k (Old.interp t γ)) (New.respect e δ) (lift-program t γ δ h)

  normalize-after-growth : ∀ {Γ A k} (t : L.Term Γ A)
    (γ : Old.Valuation Γ k) (δ : New.Valuation Γ k) →
    (∀ {B} (v : L.Var Γ B) → Rel B k (γ v) (δ v)) →
    Rel A k (Old.interp t γ) (New.interp (L.embed (L.nf t)) δ)
  normalize-after-growth t = lift-conversion (N.normalizes t)
