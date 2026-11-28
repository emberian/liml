{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePrincipalBeta where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Transport using (transport⁻Transport)
open import Cubical.Foundations.GroupoidLaws using (symDistr)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeReadback as R
import GenerativeEmbedding
import PureLambdaDenotation
import GenerativeWarrantInterpretation
import GenerativeWarrants
import GenerativeSingleWarrants
import GenerativeAtCoherence

-- Moving the open result across a conversion and then closing it agrees
-- with closing the original result and applying the written conversion.
private
  close-cast : ∀ {ℓ} (Q : I → I → Type ℓ) (h : (j : I) → Q i1 j) →
    transport (λ i → Q (~ i) i1) (h i1) ≡
    transport (λ j → Q i0 j) (transport (λ i → Q (~ i) i0) (h i0))
  close-cast Q h = sym (fromPathP {A = Q i0} (λ j → transport (λ i → Q (~ i) j) (h j)))

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (WEnv; evalW; atLine; extendW)
  open GenerativeSingleWarrants.Model K T Answers using (at-convert)
  open GenerativeAtCoherence.Model K T Answers using (at-square)
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries)
  open GenerativeEmbedding.Model K T Answers using (El; convert-family)
  open PureLambdaDenotation.Model K T using (Env; Val; eval; sound; extend; subEnv; substitution; single-extend)

  private
    variable
      Γ : L.Ctx
      a b : L.Ty
      s : G.Tel Γ
      A : G.Ty Γ a
      F : G.Ty (Γ L.▻ a) b

  -- A pair may be under arbitrarily many conversions before projection.
  first-body : ∀ {x y} (V : G.Valid s) (h : G.Has s (G.sigma A F) (L.pairT x y))
    (ρ : Env _) (η : WEnv s ρ) →
    fst (evalW h ρ η) ≡ evalW (R.take-first V h) ρ η
  first-body V (G.pair F d k) ρ η = refl
  first-body {x = x} {y} V (G.conv (G.eq-sigma e f) F h) ρ η =
    sym (fromPathP {A = λ i → convert-family e ρ (eval x ρ) i} (λ i →
      fst (transport-filler (convert-family (G.eq-sigma e f) ρ (eval (L.pairT x y) ρ)) (evalW h ρ η) i)))
    ∙ cong (transport (convert-family e ρ (eval x ρ))) (first-body V h ρ η)

  first-beta : ∀ {x y} (V : G.Valid s) (A₀ : G.Form s A)
    (h : G.Has s (G.sigma A F) (L.pairT x y)) (ρ : Env _) (η : WEnv s ρ) →
    evalW (G.first A₀ h) ρ η ≡ evalW (R.take-first V h) ρ η
  first-beta V A₀ = first-body V

  second-body : ∀ {x y} (V : G.Valid s) (h : G.Has s (G.sigma A F) (L.pairT x y))
    (ρ : Env _) (η : WEnv s ρ) →
    transport (sym (atLine F (L.firstT (L.pairT x y)) ρ (eval y ρ))) (snd (evalW h ρ η)) ≡
    evalW (R.take-second V h) ρ η
  second-body {F = F} {x = x} {y} V (G.pair d p q) ρ η =
    close-cast (λ i j → square i j) (λ _ → transport (atLine F x ρ (eval y ρ)) (evalW q ρ η))
    ∙ cong (transport (convert-family (C.at-cong back F) ρ (eval y ρ)))
        (transport⁻Transport (atLine F x ρ (eval y ρ)) (evalW q ρ η))
    where
    back = L.eq-sym (L.eq-beta-first x y)
    square = at-square F back ρ (eval y ρ)
  second-body {x = x} {y} V (G.conv (G.eq-sigma e f) d h) ρ η =
    close-cast (λ i j → at-convert k f ρ (eval y ρ) i j)
      (λ i → snd (transport-filler (convert-family (G.eq-sigma e f) ρ (eval (L.pairT x y) ρ)) (evalW h ρ η) i))
    ∙ cong (transport (convert-family (C.sub-eq (L.single k) f) ρ (eval y ρ))) (second-body V h ρ η)
    where k = L.firstT (L.pairT x y)

  second-beta : ∀ {x y} (V : G.Valid s) (A₀ : G.Form s A) (F₀ : G.Form (G.snoc s A) F)
    (h : G.Has s (G.sigma A F) (L.pairT x y)) (ρ : Env _) (η : WEnv s ρ) →
    evalW (G.second A₀ F₀ h) ρ η ≡ evalW (R.take-second V h) ρ η
  second-beta V A₀ F₀ = second-body V

  -- The substitution lemma supplies only the bare lambda case. A function
  -- carrying a converted domain needs the inverse warrant conversion at the
  -- argument, and the specialized codomain conversion at its returned ticket.
  SingleCall : Type ℓ
  SingleCall = ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {x body}
    (k : G.Has s A x) (d : G.Has (G.snoc s A) F body) (ρ : Env Γ) (η : WEnv s ρ) →
    PathP (λ i → El (G.atTy F x) ρ (sound (L.eq-beta body x) ρ i))
      (transport (sym (atLine F x ρ (eval (L.app (L.lam body) x) ρ)))
        (evalW d (extend ρ (eval x ρ)) (extendW η (evalW k ρ η))))
      (evalW (Z.singleHas k d) ρ η)

  -- Naturality of substitution opens the written family while changing
  -- the denoted value. Beta traverses that opening in reverse and records
  -- the path in the original return family throughout.
  close-single : ∀ {x body} (k : G.Has s A x) (d : G.Has (G.snoc s A) F body)
    (ρ : Env _) (η : WEnv s ρ) →
    let opened = substitution (L.single x) body ρ ∙ (λ i → eval body (λ v → single-extend x ρ v (~ i)))
    in PathP (λ i → atLine F x ρ (opened i) i)
         (evalW (Z.singleHas k d) ρ η)
         (evalW d (extend ρ (eval x ρ)) (extendW η (evalW k ρ η))) →
       PathP (λ i → El (G.atTy F x) ρ (sound (L.eq-beta body x) ρ i))
         (transport (sym (atLine F x ρ (eval (L.app (L.lam body) x) ρ)))
           (evalW d (extend ρ (eval x ρ)) (extendW η (evalW k ρ η))))
         (evalW (Z.singleHas k d) ρ η)
  close-single {F = F} {x = x} {body} k d ρ η h =
    subst (λ p → PathP (λ i → El (G.atTy F x) ρ (p i))
      (transport (sym (atLine F x ρ (eval (L.app (L.lam body) x) ρ)))
        (evalW d (extend ρ (eval x ρ)) (extendW η (evalW k ρ η))))
      (evalW (Z.singleHas k d) ρ η))
      (symDistr first second) ((λ i → transport (λ j → atLine F x ρ (opened (~ i)) ((~ i) ∧ (~ j))) (h (~ i)))
        ▷ transportRefl (evalW (Z.singleHas k d) ρ η))
    where
    first = substitution (L.single x) body ρ
    second : eval body (subEnv (L.single x) ρ) ≡ eval body (extend ρ (eval x ρ))
    second i = eval body (λ v → single-extend x ρ v (~ i))
    opened = first ∙ second

  private
    inverse : ∀ {A C′ : G.Ty Γ a} (e : A G.≅ C′) (ρ : Env Γ) (x : Val a) →
      convert-family (C.eq-sym e) ρ x ≡ sym (convert-family e ρ x)
    inverse G.eq-name ρ x = refl
    inverse (G.eq-reply e) ρ x = refl
    inverse (G.eq-pi e f) ρ g i j =
      (x : Val _) → inverse e ρ x i j → inverse f (extend ρ x) (g x) i j
    inverse (G.eq-sigma e f) ρ v i j =
      Σ (inverse e ρ (fst v) i j) (λ _ → inverse f (extend ρ (fst v)) (snd v) i j)

  beta-body : ∀ {x body} → SingleCall → (V : G.Valid s)
    (h : G.Has s (G.pi A F) (L.lam body)) (k : G.Has s A x) (ρ : Env _) (η : WEnv s ρ) →
    PathP (λ i → El (G.atTy F x) ρ (sound (L.eq-beta body x) ρ i))
      (transport (sym (atLine F x ρ (eval (L.app (L.lam body) x) ρ)))
        (evalW h ρ η (eval x ρ) (evalW k ρ η)))
      (evalW (R.apply-body V h k) ρ η)
  beta-body one V (G.lam A₀ d) k = one k d
  beta-body {x = x} {body} one V (G.conv (G.eq-pi e f) ok h) k ρ η =
    close-cast (λ i j → at-convert x f ρ (value i0) i j)
      (λ i → transport-filler (convert-family (G.eq-pi e f) ρ (eval (L.lam body) ρ)) (evalW h ρ η) i u (argument i))
    ◁ (λ i → transport (convert-family (C.sub-eq (L.single x) f) ρ (value i))
        (beta-body one V h k′ ρ η i))
    where
    u = eval x ρ
    value = sound (L.eq-beta body x) ρ
    k′ = G.conv (C.eq-sym e) (R.pi-domain (Z.formation V h)) k
    argument : PathP (λ i → convert-family e ρ u i) (evalW k′ ρ η) (evalW k ρ η)
    argument = cong (λ p → transport p (evalW k ρ η)) (inverse e ρ u) ◁
      (λ i → transport-filler (sym (convert-family e ρ u)) (evalW k ρ η) (~ i))

  beta-from-single : ∀ {x body} → SingleCall → (V : G.Valid s) (F₀ : G.Form (G.snoc s A) F)
    (h : G.Has s (G.pi A F) (L.lam body)) (k : G.Has s A x) →
    Carries (L.eq-beta body x) (G.app F₀ h k) (R.apply-body V h k)
  beta-from-single one V F₀ = beta-body one V
