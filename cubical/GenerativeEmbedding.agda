{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEmbedding where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import DependentInterfaceSyntax
import PureLambdaSyntax as L
import GenerativeTelescope as G

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Old = DependentInterfaceSyntax.Language Key Ticket Answers
  module I = Old.I
  module D = I.D

  -- The value of a key determines its reply type. A dependent product
  -- consumes both the arity value and its input evidence.
  El : ∀ {Γ a} → G.Ty Γ a → D.Env Γ → D.Val a → Type ℓ
  El G.name ρ k = Unit*
  El (G.reply k) ρ v = Answers (D.eval k ρ) v
  El (G.pi A B) ρ f = (x : D.Val _) → El A ρ x → El B (D.extend ρ x) (f x)
  El (G.sigma A B) ρ p = Σ (El A ρ (fst p)) (λ _ → El B (D.extend ρ (fst p)) (snd p))

  family : ∀ {Γ a} (Ω : I.Context Γ) → G.Ty Γ a → I.Family Ω a
  family Ω A γ = El A (I.env Ω γ)

  worlds : ∀ {Γ} → G.Tel Γ → I.Context Γ
  worlds G.root = I.context Unit* (λ _ ())
  worlds (G.snoc T A) = I.extend (worlds T) (family (worlds T) A)

  EnvLine : ∀ {Γ} → D.Env Γ → D.Env Γ → Type ℓ
  EnvLine {Γ} ρ η = ∀ {a} (v : L.Var Γ a) → ρ v ≡ η v

  under-ren : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (δ : D.Env Δ) (η : D.Env Γ)
    (h : EnvLine (D.renEnv r δ) η) (x : D.Val a) →
    EnvLine (D.renEnv (L.liftR r) (D.extend δ x)) (D.extend η x)
  under-ren r δ η h x L.vz = refl
  under-ren r δ η h x (L.vs v) = h v

  under-sub : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) (δ : D.Env Δ) (η : D.Env Γ)
    (h : EnvLine (D.subEnv σ δ) η) (x : D.Val a) →
    EnvLine (D.subEnv (L.liftS σ) (D.extend δ x)) (D.extend η x)
  under-sub σ δ η h x L.vz = refl
  under-sub σ δ η h x (L.vs v) = D.rename-eval L.wk (σ v) (D.extend δ x) ∙ h v

  -- Keeping the target environment explicit lets the induction follow an
  -- open binder, including when the environment carries nontrivial loops.
  ren-family : ∀ {Γ Δ a} (r : L.Ren Γ Δ) (A : G.Ty Γ a)
    (δ : D.Env Δ) (η : D.Env Γ) → EnvLine (D.renEnv r δ) η →
    (v : D.Val a) → El (G.renTy r A) δ v ≡ El A η v
  ren-family r G.name δ η h v = refl
  ren-family r (G.reply k) δ η h v i =
    Answers ((D.rename-eval r k δ ∙ cong (D.eval k) (λ j x → h x j)) i) v
  ren-family r (G.pi A B) δ η h v i =
    (x : D.Val _) → ren-family r A δ η h x i →
      ren-family (L.liftR r) B (D.extend δ x) (D.extend η x)
        (under-ren r δ η h x) (v x) i
  ren-family r (G.sigma A B) δ η h v i =
    Σ (ren-family r A δ η h (fst v) i) (λ _ →
      ren-family (L.liftR r) B (D.extend δ (fst v)) (D.extend η (fst v))
        (under-ren r δ η h (fst v)) (snd v) i)

  sub-family : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) (A : G.Ty Γ a)
    (δ : D.Env Δ) (η : D.Env Γ) → EnvLine (D.subEnv σ δ) η →
    (v : D.Val a) → El (G.subTy σ A) δ v ≡ El A η v
  sub-family σ G.name δ η h v = refl
  sub-family σ (G.reply k) δ η h v i =
    Answers ((D.substitution σ k δ ∙ cong (D.eval k) (λ j x → h x j)) i) v
  sub-family σ (G.pi A B) δ η h v i =
    (x : D.Val _) → sub-family σ A δ η h x i →
      sub-family (L.liftS σ) B (D.extend δ x) (D.extend η x)
        (under-sub σ δ η h x) (v x) i
  sub-family σ (G.sigma A B) δ η h v i =
    Σ (sub-family σ A δ η h (fst v) i) (λ _ →
      sub-family (L.liftS σ) B (D.extend δ (fst v)) (D.extend η (fst v))
        (under-sub σ δ η h (fst v)) (snd v) i)

  convert-family : ∀ {Γ a} {A B : G.Ty Γ a} → A G.≅ B → (η : D.Env Γ) (v : D.Val a) →
    El A η v ≡ El B η v
  convert-family G.eq-name η v = refl
  convert-family (G.eq-reply e) η v i = Answers (D.sound e η i) v
  convert-family (G.eq-pi m n) η v i =
    (x : D.Val _) → convert-family m η x i → convert-family n (D.extend η x) (v x) i
  convert-family (G.eq-sigma m n) η v i =
    Σ (convert-family m η (fst v) i) (λ _ → convert-family n (D.extend η (fst v)) (snd v) i)

  private
    weakened : ∀ {Γ a b} (Ω : I.Context Γ) (B : G.Ty Γ b) (A : G.Ty Γ a) →
      family (I.extend Ω (family Ω B)) (G.wkTy A) ≡ I.weaken {Ω = Ω} {A = family Ω B} (family Ω A)
    weakened Ω B A i (γ , x , h) v =
      ren-family L.wk A (D.extend (I.env Ω γ) x) (I.env Ω γ) (λ _ → refl) v i

    specialized : ∀ {Γ a b} (Ω : I.Context Γ) (A : G.Ty Γ a) (B : G.Ty (Γ L.▻ a) b)
      (x : I.Typed {Ω = Ω} (family Ω A)) →
      family Ω (G.atTy B (fst x)) ≡ I.at {Ω = Ω} {A = family Ω A} (family (I.extend Ω (family Ω A)) B) x
    specialized Ω A B (t , h) i γ v =
      sub-family (L.single t) B (I.env Ω γ) (D.extend (I.env Ω γ) (D.eval t (I.env Ω γ)))
        (λ z → sym (D.single-extend t (I.env Ω γ) z)) v i

  Entry : ∀ {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) (t : L.Term Γ a) → Type (ℓ-suc ℓ)
  Entry Ω A t = Σ[ h ∈ I.Evidence {Ω = Ω} A t ] Old.Expr Ω A (t , h)

  Provided : ∀ {Γ a} (T : G.Tel Γ) (A : G.Ty Γ a) (t : L.Term Γ a) → Type (ℓ-suc ℓ)
  Provided T A t = Entry (worlds T) (family (worlds T) A) t

  retype : ∀ {Γ a} (Ω : I.Context Γ) (t : L.Term Γ a) {A B : I.Family Ω a} →
    A ≡ B → Entry Ω A t → Entry Ω B t
  retype Ω t = subst (λ P → Entry Ω P t)

  -- Only generated positions enter this environment. Extending it accepts
  -- one actual old-language formation and retains all the previous entries.
  Variables : ∀ {Γ} → G.Tel Γ → Type (ℓ-suc ℓ)
  Variables {Γ} T = ∀ {a} (v : L.Var Γ a) → Provided T (G.lookup T v) (L.var v)

  enter : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} →
    Variables T → Old.Form (worlds T) (family (worlds T) A) → Variables (G.snoc T A)
  enter {T = T} {A} vars d L.vz =
    retype (worlds (G.snoc T A)) (L.var L.vz) (sym (weakened (worlds T) A A))
      (_ , Old.top {Ω = worlds T} d)
  enter {T = T} {A} vars d (L.vs v) =
    retype (worlds (G.snoc T A)) (L.var (L.vs v)) (sym (weakened (worlds T) A (G.lookup T v)))
      (_ , Old.wk {Ω = worlds T} d (snd (vars v)))

  mutual
    formed : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} → Variables T → G.Form T A →
      Old.Form (worlds T) (family (worlds T) A)
    formed ν G.nameF = Old.name
    formed ν (G.replyF k) = Old.reply (snd (term ν k))
    formed {T = T} ν (G.piF A B) = Old.pi {Ω = worlds T} d (formed (enter ν d) B)
      where d = formed ν A
    formed {T = T} ν (G.sigmaF A B) = Old.sigma {Ω = worlds T} d (formed (enter ν d) B)
      where d = formed ν A

    term : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} →
      Variables T → G.Has T A t → Provided T A t
    term ν (G.var v) = ν v
    term {T = T} ν (G.lam {A = A} {B = B} d b) =
      _ , Old.lam {Ω = worlds T} {A = family (worlds T) A} {B = family (worlds (G.snoc T A)) B}
        (formed ν d) (snd (term (enter ν (formed ν d)) b))
    term {T = T} ν (G.app {A = A} {B = B} {f = f₀} {x = x₀} d f x) =
      retype (worlds T) (L.app f₀ x₀) (sym (specialized (worlds T) A B (x₀ , fst arg)))
        (_ , Old.app {Ω = worlds T} {A = family (worlds T) A} {B = family (worlds (G.snoc T A)) B}
          (formed (enter ν (Old.formation (snd arg))) d) (snd (term ν f)) (snd arg))
      where arg = term ν x
    term {T = T} ν (G.pair {A = A} {B = B} {x = x₀} {y = y₀} d x y) =
      _ , Old.pair {Ω = worlds T} {A = family (worlds T) A} {B = family (worlds (G.snoc T A)) B}
        (formed (enter ν (Old.formation (snd arg))) d) (snd arg)
        (snd (retype (worlds T) y₀ (specialized (worlds T) A B (x₀ , fst arg)) (term ν y)))
      where arg = term ν x
    term {T = T} ν (G.first {A = A} {B = B} d p) =
      _ , Old.first {Ω = worlds T} {A = family (worlds T) A} {B = family (worlds (G.snoc T A)) B}
        (formed ν d) (snd (term ν p))
    term {T = T} ν (G.second {A = A} {B = B} {p = p₀} d e p) =
      retype (worlds T) (L.secondT p₀)
        (sym (specialized (worlds T) A B (L.firstT p₀ , λ γ → fst (fst pair γ))))
        (_ , Old.second {Ω = worlds T} {A = family (worlds T) A} {B = family (worlds (G.snoc T A)) B}
          (formed ν d) (formed (enter ν (formed ν d)) e) (snd pair))
      where pair = term ν p
    term {T = T} ν (G.conv {t = u} eq d t) =
      retype (worlds T) u (λ i γ v → convert-family eq (I.env (worlds T) γ) v i) (term ν t)

  variables : ∀ {Γ} {T : G.Tel Γ} → G.Valid T → Variables T
  variables G.rootV ()
  variables (G.snocV e d) = enter ν (formed ν d)
    where ν = variables e

  authored : ∀ {Γ a} {T : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} →
    G.Valid T → G.Has T A t → Provided T A t
  authored ok = term (variables ok)
