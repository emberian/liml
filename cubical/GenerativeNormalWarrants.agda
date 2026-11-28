{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalWarrants where

open import Cubical.Foundations.Prelude
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaSyntax as L
import PureLambdaDenotation
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeWarrants
import GenerativeEmbedding
import GenerativeSingleWarrants
import GenerativeHeadWarrants as Head
import GenerativeWarrantRelation
import GenerativeRelatedEnvironments
import GenerativeConversionCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open Head.Model K T Answers using (View; view; peel)
  open Head using (Head; asHas)
  open PureLambdaDenotation.Model K T using (Env; Val; eval; extend)
  open GenerativeEmbedding.Model K T Answers using (El; convert-family)
  open GenerativeWarrants.Model K T Answers using (WEnv; evalW; extendW; atLine)
  open GenerativeSingleWarrants.Model K T Answers using (at-convert)
  open GenerativeWarrantRelation.Model.At K T Answers using (Rel; align; between)
  open GenerativeRelatedEnvironments.Model K T Answers using (Slots; bind-slots; same-slots; principal)
  open GenerativeConversionCoherence.Model K T Answers using (unit)

  -- Differently annotated lambdas can bind distinct but convertible
  -- written domains. Their bodies run in these two related environments.
  record Cuts (Γ : L.Ctx) : Type ℓ where
    constructor runs
    field
      s u : S.Tel Γ
      ρ : Env Γ
      η : WEnv s ρ
      ξ : WEnv u ρ
      slots : Slots s u ρ η ξ
  open Cuts

  private
    enter : ∀ {Γ a} (r : Cuts Γ) {A B : S.Ty Γ a} (e : A S.≅ B) (x : Val a)
      {w : El A (ρ r) x} {z : El B (ρ r) x} → Rel (ρ r) x e w z → Cuts (Γ L.▻ a)
    enter r {A} {B} e x {w} {z} p = runs (S.snoc (s r) A) (S.snoc (u r) B) (extend (ρ r) x)
      (extendW {s = s r} {A} {ρ r} {x} (η r) w) (extendW {s = u r} {B} {ρ r} {x} (ξ r) z)
      (bind-slots {s = s r} {u r} {ρ r} {η r} {ξ r} (slots r) e x {w} {z} p)

    Evidence : ∀ {Γ a} (r : Cuts Γ) {A B : S.Ty Γ a} {t : L.Term Γ a} (e : A S.≅ B) →
      S.Has (s r) A t → S.Has (u r) B t → Type ℓ
    Evidence r {t = t} e h k = Rel (ρ r) (eval t (ρ r)) e (evalW h (ρ r) (η r)) (evalW k (ρ r) (ξ r))

    head-conversion : ∀ {Γ a} (r : Cuts Γ) (n : L.Ne Γ a) {A B : S.Ty Γ a} →
      S.Has (s r) A (L.embedNe n) → S.Has (u r) B (L.embedNe n) → A S.≅ B
    head-conversion r n = principal {s = s r} {u r} {ρ r} {η r} {ξ r} n (slots r)

    compare-heads : ∀ {Γ a} (r : Cuts Γ) {A B : S.Ty Γ a} {t : L.Term Γ a} (e : A S.≅ B)
      (h : S.Has (s r) A t) (k : S.Has (u r) B t) →
      (∀ {A₀ B₀} (c : A₀ S.≅ B₀) (p : Head (s r) A₀ t) (q : Head (u r) B₀ t) →
        Evidence r c (asHas p) (asHas q)) → Evidence r e h k
    compare-heads r {t = t} e h k compare with peel h | peel k
    ... | view _ p d s₀ | view _ q f s₁ = between (ρ r) (eval t (ρ r)) d e f
      (s₀ (ρ r) (η r)) (compare (C.eq-trans d (C.eq-trans e (C.eq-sym f))) p q) (s₁ (ρ r) (ξ r))

  mutual
    normal : ∀ {Γ a} (n : L.Nf Γ a) (r : Cuts Γ) {A B : S.Ty Γ a} (e : A S.≅ B)
      (h : S.Has (s r) A (L.embed n)) (k : S.Has (u r) B (L.embed n)) → Evidence r e h k
    normal n r e h k = compare-heads r e h k (normal-head n r)

    neutral : ∀ {Γ a} (n : L.Ne Γ a) (r : Cuts Γ) {A B : S.Ty Γ a} (e : A S.≅ B)
      (h : S.Has (s r) A (L.embedNe n)) (k : S.Has (u r) B (L.embedNe n)) → Evidence r e h k
    neutral n r e h k = compare-heads r e h k (neutral-head n r)

    normal-head : ∀ {Γ a} (n : L.Nf Γ a) (r : Cuts Γ) {A B : S.Ty Γ a} (e : A S.≅ B)
      (h : Head (s r) A (L.embed n)) (k : Head (u r) B (L.embed n)) → Evidence r e (asHas h) (asHas k)
    normal-head (L.atomK n) r = neutral-head n r
    normal-head (L.atomT n) r = neutral-head n r
    normal-head (L.abs n) r (S.eq-pi e f) (Head.lamH _ h) (Head.lamH _ k) i x =
      funExtNonDep {A = λ j → convert-family e (ρ r) x j}
        {B = λ j → convert-family f (extend (ρ r) x) (eval (L.embed n) (extend (ρ r) x)) j}
        (λ {w} {z} p → normal n (enter r e x {w} {z} p) f h k) i
    normal-head (L.pairN x y) r (S.eq-sigma e f) (Head.pairH _ h l) (Head.pairH _ k m) i =
      normal x r e h k i ,
      transport (λ j → at-convert (L.embed x) f (ρ r) (eval (L.embed y) (ρ r)) j i)
        (normal y r (C.sub-eq (L.single (L.embed x)) f) l m i)


    neutral-head : ∀ {Γ a} (n : L.Ne Γ a) (r : Cuts Γ) {A B : S.Ty Γ a} (e : A S.≅ B)
      (h : Head (s r) A (L.embedNe n)) (k : Head (u r) B (L.embedNe n)) → Evidence r e (asHas h) (asHas k)
    neutral-head (L.head v) r e (Head.varH .v) (Head.varH .v) =
      align (ρ r) (ρ r v) (fst (slots r v)) e (snd (slots r v))
    neutral-head (f L.· x) r e (Head.appH _ h l) (Head.appH _ k m) with head-conversion r f h k
    ... | S.eq-pi d c = align (ρ r) v (C.sub-eq (L.single (L.embed x)) c) e
      (λ i → transport (λ j → at-convert (L.embed x) c (ρ r) v (~ j) i)
        (neutral f r (S.eq-pi d c) h k i arg (normal x r d l m i)))
      where
      arg = eval (L.embed x) (ρ r)
      v = eval (L.embedNe f) (ρ r) arg
    neutral-head (L.firstN n) r e (Head.firstH _ h) (Head.firstH _ k) with head-conversion r n h k
    ... | S.eq-sigma d c = align (ρ r) (fst (eval (L.embedNe n) (ρ r))) d e
      (λ i → fst (neutral n r (S.eq-sigma d c) h k i))
    neutral-head (L.secondN n) r e (Head.secondH _ _ h) (Head.secondH _ _ k) with head-conversion r n h k
    ... | S.eq-sigma d c = align (ρ r) v (C.sub-eq (L.single x) c) e
      (λ i → transport (λ j → at-convert x c (ρ r) v (~ j) i)
        (snd (neutral n r (S.eq-sigma d c) h k i)))
      where
      x = L.firstT (L.embedNe n)
      v = snd (eval (L.embedNe n) (ρ r))


  -- An equality of emitted trees may be presented by any path in the
  -- finite syntax. Opening it also moves the returned erased value.
  normal-along : ∀ {Γ a} {n m : L.Nf Γ a} (p : n ≡ m) (r : Cuts Γ)
    {A B : S.Ty Γ a} (e : A S.≅ B)
    (h : S.Has (s r) A (L.embed n)) (k : S.Has (u r) B (L.embed m)) →
    PathP (λ i → convert-family e (ρ r) (eval (L.embed (p i)) (ρ r)) i)
      (evalW h (ρ r) (η r)) (evalW k (ρ r) (ξ r))
  normal-along {n = n} p r {B = B} e h = J
    (λ m q → (k : S.Has (u r) B (L.embed m)) →
      PathP (λ i → convert-family e (ρ r) (eval (L.embed (q i)) (ρ r)) i)
        (evalW h (ρ r) (η r)) (evalW k (ρ r) (ξ r)))
    (normal n r e h) p

  -- All annotations may be reconstructed independently. Agreement
  -- concerns the computed proof object at a fixed run's warrant slots.
  normal-agrees : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} (n : L.Nf Γ a)
    (h k : S.Has s A (L.embed n)) (ρ : Env Γ) (η : WEnv s ρ) → evalW h ρ η ≡ evalW k ρ η
  normal-agrees {s = s} {A} n h k ρ η = subst (λ p → PathP (λ i → p i) (evalW h ρ η) (evalW k ρ η))
    (unit A ρ (eval (L.embed n) ρ))
    (normal n (runs s s ρ η η (same-slots s ρ η)) (C.eq-refl A) h k)
