{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrants where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeEmbedding

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module B = GenerativeEmbedding.Model K T Answers
  module D = B.D
  module I = B.I

  WEnv : ∀ {Γ} → S.Tel Γ → D.Env Γ → Type ℓ
  WEnv {Γ} s ρ = ∀ {a} (v : L.Var Γ a) → B.El (S.lookup s v) ρ (ρ v)

  wkLine : ∀ {Γ a b} (A : S.Ty Γ a) (ρ : D.Env Γ) (x : D.Val b) (v : D.Val a) →
    B.El (S.wkTy A) (D.extend ρ x) v ≡ B.El A ρ v
  wkLine A ρ x v = B.ren-family L.wk A (D.extend ρ x) ρ (λ _ → refl) v

  atLine : ∀ {Γ a b} (F : S.Ty (Γ L.▻ a) b) (t : L.Term Γ a) (ρ : D.Env Γ) (v : D.Val b) →
    B.El (S.atTy F t) ρ v ≡ B.El F (D.extend ρ (D.eval t ρ)) v
  atLine F t ρ v = B.sub-family (L.single t) F ρ (D.extend ρ (D.eval t ρ))
    (λ z → sym (D.single-extend t ρ z)) v

  extendW : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {ρ : D.Env Γ} {x : D.Val a} →
    WEnv s ρ → B.El A ρ x → WEnv (S.snoc s A) (D.extend ρ x)
  extendW {A = A} {ρ} {x} η w L.vz = transport (sym (wkLine A ρ x x)) w
  extendW {s = s} {ρ = ρ} {x} η w (L.vs v) = transport (sym (wkLine (S.lookup s v) ρ x (ρ v))) (η v)

  evalW : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t : L.Term Γ a} →
    S.Has s A t → (ρ : D.Env Γ) → WEnv s ρ → B.El A ρ (D.eval t ρ)
  evalW (S.var v) ρ η = η v
  evalW (S.lam A b) ρ η x h = evalW b (D.extend ρ x) (extendW η h)
  evalW (S.app {B = F} {f = f} {x} d p q) ρ η =
    transport (sym (atLine F x ρ (D.eval f ρ (D.eval x ρ)))) (evalW p ρ η (D.eval x ρ) (evalW q ρ η))
  evalW (S.pair {B = F} {x} {y} d p q) ρ η =
    evalW p ρ η , transport (atLine F x ρ (D.eval y ρ)) (evalW q ρ η)
  evalW (S.first d p) ρ η = fst (evalW p ρ η)
  evalW (S.second {B = F} {p} d e q) ρ η =
    transport (sym (atLine F (L.firstT p) ρ (snd (D.eval p ρ)))) (snd (evalW q ρ η))
  evalW (S.conv {t = t} eq d h) ρ η = transport (B.convert-family eq ρ (D.eval t ρ)) (evalW h ρ η)

  -- Reading a retyped receipt projects the actual cast of its warrant.
  read-cast : ∀ {Γ a} (Ω : I.Context Γ) (t : L.Term Γ a) {A C : I.Family Ω a}
    (p : A ≡ C) (h : B.Entry Ω A t) (γ : I.World Ω) →
    fst (B.retype Ω t p h) γ ≡ transport (λ i → p i γ (D.eval t (I.env Ω γ))) (fst h γ)
  read-cast Ω t {A} p h γ = J
    (λ C r → fst (B.retype Ω t r h) γ ≡ transport (λ i → r i γ (D.eval t (I.env Ω γ))) (fst h γ))
    (cong (λ z → fst z γ) (substRefl {B = λ P → B.Entry Ω P t} h) ∙ sym (transportRefl (fst h γ))) p

  read-vars : ∀ {Γ} {s : S.Tel Γ} → B.Variables s → (γ : I.World (B.worlds s)) → WEnv s (I.env (B.worlds s) γ)
  read-vars ν γ v = fst (ν v) γ

  read-enter : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a}
    (ν : B.Variables s) (d : B.Old.Form (B.worlds s) (B.family (B.worlds s) A))
    (γ : I.World (B.worlds s)) (x : D.Val a) (h : B.El A (I.env (B.worlds s) γ) x) →
    Path (WEnv (S.snoc s A) (D.extend (I.env (B.worlds s) γ) x))
      (read-vars {s = S.snoc s A} (B.enter {T = s} {A} ν d) (γ , x , h))
      (extendW {s = s} {A} {I.env (B.worlds s) γ} {x} (read-vars {s = s} ν γ) h)
  read-enter {s = s} {A} ν d γ x h i v = edge v i
    where
    Ω = B.worlds s
    Ω′ = B.worlds (S.snoc s A)
    z = γ , x , h
    weaken-line : ∀ {b} (C : S.Ty _ b) → I.weaken {Ω = Ω} {A = B.family Ω A} (B.family Ω C) ≡ B.family Ω′ (S.wkTy C)
    weaken-line C j (δ , y , _) v = wkLine C (I.env Ω δ) y v (~ j)
    edge : ∀ {b} (v : L.Var (_ L.▻ _) b) →
      read-vars {s = S.snoc s A} (B.enter {T = s} {A} ν d) z v ≡
      extendW {s = s} {A} {I.env Ω γ} {x} (read-vars {s = s} ν γ) h v
    edge L.vz = read-cast Ω′ (L.var L.vz) (weaken-line A) (_ , B.Old.top {Ω = Ω} d) z
    edge (L.vs v) = read-cast Ω′ (L.var (L.vs v)) (weaken-line (S.lookup s v)) (_ , B.Old.wk {Ω = Ω} d (snd (ν v))) z
      ∙ cong (transport (sym (wkLine (S.lookup s v) (I.env Ω γ) x (I.env Ω γ v))))
          (substRefl {B = B.family Ω (S.lookup s v) γ} (fst (ν v) γ))

  -- This equality relates a program's computed warrant to its actual
  -- legacy derivation. It does not require uniqueness of elements of Answers.
  read-term : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t : L.Term Γ a}
    (d : S.Has s A t) (ν : B.Variables s) (γ : I.World (B.worlds s)) →
    fst (B.term ν d) γ ≡ evalW d (I.env (B.worlds s) γ) (read-vars ν γ)
  read-term (S.var v) ν γ = refl
  read-term {s = s} (S.lam {A = A} d b) ν γ i x h =
    (read-term b (B.enter ν (B.formed ν d)) (γ , x , h)
     ∙ cong (evalW b _) (read-enter {s = s} {A} ν (B.formed ν d) γ x h)) i
  read-term {s = s} (S.app {A = A} {B = F} {f = f} {x} d p q) ν γ =
    read-cast Ω (L.app f x) (sym specialization)
      (_ , B.Old.app {Ω = Ω} {A = B.family Ω A} {B = B.family (B.worlds (S.snoc s A)) F}
         (B.formed (B.enter ν (B.Old.formation (snd (B.term ν q)))) d)
         (snd (B.term ν p)) (snd (B.term ν q))) γ
      ∙ cong (transport (sym (atLine F x ρ (D.eval f ρ (D.eval x ρ)))))
        (λ i → read-term p ν γ i (D.eval x ρ) (read-term q ν γ i))
    where
    Ω = B.worlds s
    ρ = I.env Ω γ
    specialization : B.family Ω (S.atTy F x) ≡ I.at {Ω = Ω} {A = B.family Ω A}
      (B.family (B.worlds (S.snoc s A)) F) (x , fst (B.term ν q))
    specialization i δ v = atLine F x (I.env Ω δ) v i
  read-term {s = s} (S.pair {A = A} {B = F} {x} {y} d p q) ν γ i = read-term p ν γ i , body i
    where
    Ω = B.worlds s
    ρ = I.env Ω γ
    specialization : B.family Ω (S.atTy F x) ≡ I.at {Ω = Ω} {A = B.family Ω A}
      (B.family (B.worlds (S.snoc s A)) F) (x , fst (B.term ν p))
    specialization j δ v = atLine F x (I.env Ω δ) v j
    body = read-cast Ω y specialization (B.term ν q) γ ∙ cong (transport (atLine F x ρ (D.eval y ρ))) (read-term q ν γ)
  read-term (S.first d p) ν γ i = fst (read-term p ν γ i)
  read-term {s = s} (S.second {A = A} {B = F} {p} d e q) ν γ =
    read-cast Ω (L.secondT p) (sym specialization)
      (_ , B.Old.second {Ω = Ω} {A = B.family Ω A} {B = B.family (B.worlds (S.snoc s A)) F}
        (B.formed ν d) (B.formed (B.enter ν (B.formed ν d)) e) (snd (B.term ν q))) γ
      ∙ cong (transport (sym (atLine F (L.firstT p) ρ (snd (D.eval p ρ))))) (cong snd (read-term q ν γ))
    where
    Ω = B.worlds s
    ρ = I.env Ω γ
    specialization : B.family Ω (S.atTy F (L.firstT p)) ≡ I.at {Ω = Ω} {A = B.family Ω A}
      (B.family (B.worlds (S.snoc s A)) F) (L.firstT p , λ δ → fst (fst (B.term ν q) δ))
    specialization j δ v = atLine F (L.firstT p) (I.env Ω δ) v j
  read-term {s = s} (S.conv {t = t} eq d q) ν γ =
    read-cast Ω t (λ i δ v → B.convert-family eq (I.env Ω δ) v i) (B.term ν q) γ
      ∙ cong (transport (B.convert-family eq (I.env Ω γ) (D.eval t (I.env Ω γ)))) (read-term q ν γ)
    where Ω = B.worlds s
