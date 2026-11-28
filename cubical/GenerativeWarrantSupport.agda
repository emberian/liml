{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantSupport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _or_; or-comm)
import PureLambdaNormal as L
import GenerativeTelescope as S
import GenerativeReadback as R
import GenerativeWarrants

private
  same-slot : ∀ {Γ a b} → L.Var Γ a → L.Var Γ b → Bool
  same-slot L.vz L.vz = true
  same-slot L.vz (L.vs w) = false
  same-slot (L.vs v) L.vz = false
  same-slot (L.vs v) (L.vs w) = same-slot v w

  same : ∀ {Γ a} (v : L.Var Γ a) → same-slot v v ≡ true
  same L.vz = refl
  same (L.vs v) = same v

  on-left : ∀ {a} b → a ≡ true → (a or b) ≡ true
  on-left b e i = e i or b

  on-right : ∀ a {b} → b ≡ true → (a or b) ≡ true
  on-right a {b} e = or-comm a b ∙ on-left a e

-- The fixed raw environment supplies the values needed to interpret keys.
-- This finite predicate selects just the handles whose warrants can be
-- read by this written term. Under a binder, test the same older handle.
uses : ∀ {Γ a b} → L.Term Γ a → L.Var Γ b → Bool
uses (L.var w) v = same-slot v w
uses (L.lam t) v = uses t (L.vs v)
uses (L.app f x) v = uses f v or uses x v
uses (L.pairT x y) v = uses x v or uses y v
uses (L.firstT p) v = uses p v
uses (L.secondT p) v = uses p v

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrants.Model K T Answers using (module B; module D; WEnv; wkLine; atLine; extendW; evalW)

  Sparse : ∀ {Γ a} → S.Tel Γ → L.Term Γ a → D.Env Γ → Type ℓ
  Sparse {Γ} s t ρ = ∀ {b} (v : L.Var Γ b) → uses t v ≡ true → B.El (S.lookup s v) ρ (ρ v)

  restrict : ∀ {Γ a} {s : S.Tel Γ} (t : L.Term Γ a) {ρ : D.Env Γ} → WEnv s ρ → Sparse s t ρ
  restrict t η v _ = η v

  private
    enter : ∀ {Γ a b} {s : S.Tel Γ} {A : S.Ty Γ a} {t : L.Term (Γ L.▻ a) b}
      {ρ : D.Env Γ} {x : D.Val a} → Sparse s (L.lam t) ρ → B.El A ρ x → Sparse (S.snoc s A) t (D.extend ρ x)
    enter {A = A} {ρ = ρ} {x} η h L.vz _ = transport (sym (wkLine A ρ x x)) h
    enter {s = s} {ρ = ρ} {x} η h (L.vs v) live = transport (sym (wkLine (S.lookup s v) ρ x (ρ v))) (η v live)

  -- This pure evaluator requires an authored typing derivation, and can
  -- run with a genuinely missing receipt at an unused slot. It supplies
  -- no inhabitant of the full telescope and issues no execution warrant.
  eval : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t} →
    S.Has s A t → (ρ : D.Env Γ) → Sparse s t ρ → B.El A ρ (D.eval t ρ)
  eval (S.var v) ρ η = η v (same v)
  eval {s = s} (S.lam {A = A} {t = t} F h) ρ η x w =
    eval h (D.extend ρ x) (enter {s = s} {A} {t = t} {ρ} {x} η w)
  eval (S.app {B = F} {f = f} {x} F₀ h k) ρ η =
    transport (sym (atLine F x ρ (D.eval f ρ (D.eval x ρ))))
      (eval h ρ (λ v p → η v (on-left (uses x v) p)) (D.eval x ρ)
        (eval k ρ (λ v p → η v (on-right (uses f v) p))))
  eval (S.pair {B = F} {x} {y} F₀ h k) ρ η =
    eval h ρ (λ v p → η v (on-left (uses y v) p)) ,
    transport (atLine F x ρ (D.eval y ρ)) (eval k ρ (λ v p → η v (on-right (uses x v) p)))
  eval (S.first F h) ρ η = fst (eval h ρ η)
  eval (S.second {B = F} {p} A F₀ h) ρ η = transport (sym (atLine F (L.firstT p) ρ (snd (D.eval p ρ)))) (snd (eval h ρ η))
  eval (S.conv {t = t} q F h) ρ η = transport (B.convert-family q ρ (D.eval t ρ)) (eval h ρ η)

  agrees : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t} (d : S.Has s A t)
    (ρ : D.Env Γ) (η : Sparse s t ρ) (full : WEnv s ρ) →
    (∀ {b} (v : L.Var Γ b) (live : uses t v ≡ true) → η v live ≡ full v) →
    eval d ρ η ≡ evalW d ρ full
  agrees (S.var v) ρ η full ok = ok v (same v)
  agrees {s = s} (S.lam {A = A} {t = body} F h) ρ η full ok =
    funExt λ x → funExt λ w → agrees h (D.extend ρ x) (enter {s = s} {A} {t = body} {ρ} {x} η w)
      (extendW {s = s} {A} {ρ} {x} full w) λ where
        L.vz live → refl
        (L.vs v) live → cong (transport (sym (wkLine (S.lookup s v) ρ x (ρ v)))) (ok v live)
  agrees (S.app {B = F} {f = f} {x} F₀ h k) ρ η full ok i =
    transport (sym (atLine F x ρ (D.eval f ρ (D.eval x ρ))))
      (agrees h ρ _ full (λ v p → ok v (on-left (uses x v) p)) i (D.eval x ρ)
        (agrees k ρ _ full (λ v p → ok v (on-right (uses f v) p)) i))
  agrees (S.pair {B = F} {x} {y} F₀ h k) ρ η full ok i =
    agrees h ρ _ full (λ v p → ok v (on-left (uses y v) p)) i ,
    transport (atLine F x ρ (D.eval y ρ)) (agrees k ρ _ full (λ v p → ok v (on-right (uses x v) p)) i)
  agrees (S.first F h) ρ η full ok i = fst (agrees h ρ η full ok i)
  agrees (S.second {B = F} {p} A F₀ h) ρ η full ok i =
    transport (sym (atLine F (L.firstT p) ρ (snd (D.eval p ρ)))) (snd (agrees h ρ η full ok i))
  agrees (S.conv {t = t} q F h) ρ η full ok i =
    transport (B.convert-family q ρ (D.eval t ρ)) (agrees h ρ η full ok i)

  replay : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t} → S.Valid s → S.Has s A t →
    (ρ : D.Env Γ) → Sparse s (L.embed (L.nf t)) ρ → B.El A ρ (D.eval (L.embed (L.nf t)) ρ)
  replay V h ρ η = eval (R.readback V h) ρ η
