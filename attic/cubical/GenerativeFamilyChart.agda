{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFamilyChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ; isSet×; isSetRetract; isSet→SquareP)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)
open import Cubical.Data.Unit using (Unit*; tt*; isSetUnit*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (ΣPathP; PathPΣ)
import PureLambdaSyntax as L
import PureLambdaFullCoherence
import GenerativeTelescope as Tm
import GenerativeEmbedding

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module D = B.D
  module H = PureLambdaFullCoherence.Model K T
  module G = H.G
  open H.C using (World; freshWorld)

  -- A tag records each generated reply's key and all stages at which a
  -- dependent codomain can use the bound value. Branching over a higher
  -- semantic space still gives a set of tags.
  Tag : World → L.Ty → Type ℓ
  Tag w L.key = Unit*
  Tag w L.ticket = H.Graph w L.key
  Tag w (a L.⇒ b) = Tag w a × ((x : D.Val a) → Tag (freshWorld w a x) b)
  Tag w (a L.⊗ b) = Tag w a × ((x : D.Val a) → Tag (freshWorld w a x) b)

  tagSet : ∀ w a → isSet (Tag w a)
  tagSet w L.key = isSetUnit*
  tagSet w L.ticket = H.graphSet w L.key
  tagSet w (a L.⇒ b) = isSet× (tagSet w a) (isSetΠ (λ x → tagSet (freshWorld w a x) b))
  tagSet w (a L.⊗ b) = isSet× (tagSet w a) (isSetΠ (λ x → tagSet (freshWorld w a x) b))

  decode : ∀ {w} a → Tag w a → D.Val a → Type ℓ
  decode L.key _ _ = Unit*
  decode L.ticket n x = Answers (fst n) x
  decode {w} (a L.⇒ b) (d , c) f =
    (x : D.Val a) → decode {w} a d x → decode {freshWorld w a x} b (c x) (f x)
  decode {w} (a L.⊗ b) (d , c) p =
    Σ (decode {w} a d (fst p)) λ _ → decode {freshWorld w a (fst p)} b (c (fst p)) (snd p)

  Cert : World → (a : L.Ty) → (D.Val a → Type ℓ) → Type (ℓ-suc ℓ)
  Cert w a F = Σ[ n ∈ Tag w a ] decode {w} a n ≡ F

  Graph : World → L.Ty → Type (ℓ-suc ℓ)
  Graph w a = Σ[ F ∈ (D.Val a → Type ℓ) ] Cert w a F

  graphSet : ∀ w a → isSet (Graph w a)
  graphSet w a = isSetRetract (λ z → fst (snd z)) (λ n → decode {w} a n , n , refl)
    (λ { (F , n , p) i → p i , n , λ j → p (i ∧ j) }) (tagSet w a)

  private
    name-tag : ∀ {w} → Cert w L.key (λ _ → Unit*)
    name-tag = tt* , refl

    reply-tag : ∀ {w k} → H.C.Repr w L.key k → Cert w L.ticket (Answers k)
    reply-tag {k = k} h = (k , h) , refl

    pi-tag : ∀ {w a b} {F : D.Val a → Type ℓ} {C : (x : D.Val a) → D.Val b → Type ℓ} →
      Cert w a F → ((x : D.Val a) → Cert (freshWorld w a x) b (C x)) →
      Cert w (a L.⇒ b) (λ f → (x : D.Val a) → F x → C x (f x))
    pi-tag (v , p) c = (v , λ x → fst (c x)) , λ i f → (x : _) → p i x → snd (c x) i (f x)

    sigma-tag : ∀ {w a b} {F : D.Val a → Type ℓ} {C : (x : D.Val a) → D.Val b → Type ℓ} →
      Cert w a F → ((x : D.Val a) → Cert (freshWorld w a x) b (C x)) →
      Cert w (a L.⊗ b) (λ v → Σ (F (fst v)) (λ _ → C (fst v) (snd v)))
    sigma-tag (v , p) c = (v , λ x → fst (c x)) , λ i q → Σ (p i (fst q)) (λ _ → snd (c (fst q)) i (snd q))

  fresh-env : ∀ {w Γ} {γ : D.Env Γ} → G.Env⁺ w γ → (a : L.Ty) (x : D.Val a) →
    G.Env⁺ (freshWorld w a x) (D.extend γ x)
  fresh-env {w} η a x = G.extend⁺ (G.weaken η (H.includeName w a x))
    (H.reflect a (λ r → H.C.named (G.run r (H.freshName w a x))))

  chart : ∀ {w Γ a} (A : Tm.Ty Γ a) {ρ : D.Env Γ} →
    G.Env⁺ w ρ → Cert w a (B.El A ρ)
  chart {w} Tm.name η = name-tag {w}
  chart (Tm.reply k) η = reply-tag (H.reify L.key (G.eval⁺ k η))
  chart (Tm.pi {a = a} A C) η = pi-tag (chart A η) (λ x → chart C (fresh-env η a x))
  chart (Tm.sigma {a = a} A C) η = sigma-tag (chart A η) (λ x → chart C (fresh-env η a x))

  conv : ∀ {w Γ a} {A C : Tm.Ty Γ a} (e : A Tm.≅ C) {ρ : D.Env Γ} (η : G.Env⁺ w ρ) →
    PathP (λ i → Cert w a (λ x → B.convert-family e ρ x i)) (chart A η) (chart C η)
  conv {w} Tm.eq-name η i = name-tag {w}
  conv (Tm.eq-reply e) η i = reply-tag (H.reify L.key (G.sound⁺ e η i))
  conv (Tm.eq-pi {a = a} e d) η i = pi-tag (conv e η i) (λ x → conv d (fresh-env η a x) i)
  conv (Tm.eq-sigma {a = a} e d) η i = sigma-tag (conv e η i) (λ x → conv d (fresh-env η a x) i)

  Track : ∀ {w Γ} {ρ γ : D.Env Γ} → G.Env⁺ w ρ → G.Env⁺ w γ → B.EnvLine ρ γ → Type ℓ
  Track {w} {Γ} η ε q = ∀ {a} (v : L.Var Γ a) → PathP (λ i → G.P w a (q v i)) (η v) (ε v)

  ren : ∀ {w Γ Δ a} (r : L.Ren Γ Δ) (A : Tm.Ty Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.renEnv r δ) γ)
    (h : Track (λ v → η (r v)) ε q) →
    PathP (λ i → Cert w a (λ x → B.ren-family r A δ γ q x i)) (chart (Tm.renTy r A) η) (chart A ε)
  ren {w} r Tm.name η ε q h i = name-tag {w}
  ren r (Tm.reply k) {δ} {γ} η ε q h i = reply-tag (H.reify L.key (compPathP' {B = G.P _ L.key}
    (G.ren⁺ r k η) (λ j → G.eval⁺ k {γ = λ v → q v j} (λ v → h v j)) i))
  ren {w} r (Tm.pi {a = a} A C) η ε q h i = pi-tag (ren r A η ε q h i) λ x →
    ren (L.liftR r) C (fresh-env η a x) (fresh-env ε a x) _
      (λ { L.vz → refl ; (L.vs v) → λ j s → h v j (G.thenH (H.includeName w a x) s) }) i
  ren {w} r (Tm.sigma {a = a} A C) η ε q h i = sigma-tag (ren r A η ε q h i) λ x →
    ren (L.liftR r) C (fresh-env η a x) (fresh-env ε a x) _
      (λ { L.vz → refl ; (L.vs v) → λ j s → h v j (G.thenH (H.includeName w a x) s) }) i

  sub : ∀ {w Γ Δ a} (σ : L.Sub Γ Δ) (A : Tm.Ty Γ a) {δ : D.Env Δ} {γ : D.Env Γ}
    (η : G.Env⁺ w δ) (ε : G.Env⁺ w γ) (q : B.EnvLine (D.subEnv σ δ) γ)
    (h : Track (λ v → G.eval⁺ (σ v) η) ε q) →
    PathP (λ i → Cert w a (λ x → B.sub-family σ A δ γ q x i)) (chart (Tm.subTy σ A) η) (chart A ε)
  sub {w} σ Tm.name η ε q h i = name-tag {w}
  sub σ (Tm.reply k) η ε q h i = reply-tag (H.reify L.key (compPathP' {B = G.P _ L.key}
    (G.sub⁺ σ k η) (λ j → G.eval⁺ k {γ = λ v → q v j} (λ v → h v j)) i))
  sub {w} σ (Tm.pi {a = a} A C) η ε q h i = pi-tag (sub σ A η ε q h i) λ x →
    sub (L.liftS σ) C (fresh-env η a x) (fresh-env ε a x) _
      (λ { L.vz → refl ; {z} (L.vs v) → compPathP' {B = G.P (freshWorld w a x) z} (G.ren⁺ L.wk (σ v) (fresh-env η a x))
          (λ j s → h v j (G.thenH (H.includeName w a x) s)) }) i
  sub {w} σ (Tm.sigma {a = a} A C) η ε q h i = sigma-tag (sub σ A η ε q h i) λ x →
    sub (L.liftS σ) C (fresh-env η a x) (fresh-env ε a x) _
      (λ { L.vz → refl ; {z} (L.vs v) → compPathP' {B = G.P (freshWorld w a x) z} (G.ren⁺ L.wk (σ v) (fresh-env η a x))
          (λ j s → h v j (G.thenH (H.includeName w a x) s)) }) i

  tagged : ∀ {w Γ a} (A : Tm.Ty Γ a) {ρ : D.Env Γ} → G.Env⁺ w ρ → Graph w a
  tagged A {ρ} η = B.El A ρ , chart A η

  -- The family and its input value are independent coordinates. Their
  -- simultaneous motion induces the actual type in which a warrant travels.
  Point : World → L.Ty → Type (ℓ-suc ℓ)
  Point w a = Graph w a × H.Graph w a

  pointSet : ∀ w a → isSet (Point w a)
  pointSet w a = isSet× (graphSet w a) (H.graphSet w a)

  Warrant : ∀ {w a} → Point w a → Type ℓ
  Warrant z = fst (fst z) (fst (snd z))

  retag : ∀ {w a} {x y : Point w a} (p q : x ≡ y) (h : Warrant {w} {a} x) →
    subst (Warrant {w} {a}) p h ≡ subst (Warrant {w} {a}) q h
  retag {w} {a} p q h = cong (λ r → subst (Warrant {w} {a}) r h) (pointSet w a _ _ p q)

  warrant-square : ∀ {w a} {x y x′ y′ : Point w a}
    (p : x ≡ y) (q : x′ ≡ y′) (l : x ≡ x′) (r : y ≡ y′) →
    Square (cong (Warrant {w} {a}) p) (cong (Warrant {w} {a}) q)
      (cong (Warrant {w} {a}) l) (cong (Warrant {w} {a}) r)
  warrant-square {w} {a} p q l r i j = Warrant {w} {a} (isSet→SquareP (λ _ _ → pointSet w a) p q l r i j)

  -- An externally supplied family path can retain the same tags exactly
  -- through a 2-path to a tagged reference. Univalence of the interpreted
  -- families can supply additional paths outside this classification.
  classify : ∀ {w a} {x y : Graph w a} (r : x ≡ y) (p : fst x ≡ fst y) →
    (cong fst r ≡ p) ≃ PathP (λ i → Cert w a (p i)) (snd x) (snd y)
  classify {w} {a} {x} {y} r = recognizeId over (cong snd r) contraction
    where
    over : fst x ≡ fst y → Type (ℓ-suc ℓ)
    over p = PathP (λ i → Cert w a (p i)) (snd x) (snd y)
    contraction : isContr (Σ (fst x ≡ fst y) over)
    fst contraction = PathPΣ r
    snd contraction z = cong PathPΣ (graphSet w a x y r (ΣPathP z))
