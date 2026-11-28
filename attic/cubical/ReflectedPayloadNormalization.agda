{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedPayloadNormalization where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedCalculus
import ReflectedRequestSubstitution

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge
  module R = ReflectedRequestSubstitution.For Atom Edge
  open S

  -- Leaves embed the full reflected term space, including higher cells.
  -- A normal can bind a variable, retain an explicit substitution, or
  -- change type. A leaf carries no assertion about its internal syntax.
  data Normal : (Γ : Con) → Ty Γ → Type ℓ where
    leaf : ∀ {Γ a} → Tm Γ a → Normal Γ a
    lamN : ∀ {Γ a b} → Normal (Γ ▻ a) b → Normal Γ (piT a b)
    subN : ∀ {Γ Δ a} → Normal Γ a → (σ : Sub Δ Γ) → Normal Δ (pull a σ)
    asN : ∀ {Γ a b} → a ≡ b → Normal Γ a → Normal Γ b

  emit : ∀ {Γ a} → Normal Γ a → Tm Γ a
  emit (leaf v) = v
  emit (lamN n) = lam (emit n)
  emit (subN n σ) = inst (emit n) σ
  emit (asN p n) = R.cast p (emit n)

  interleaved mutual
    data Expr : (Γ : Con) → Ty Γ → Type ℓ
    term : ∀ {Γ a} → Expr Γ a → Tm Γ a

    data Expr where
      embed : ∀ {Γ a} → Tm Γ a → Expr Γ a
      abstract-body : ∀ {Γ a b} → Expr (Γ ▻ a) b → Expr Γ (piT a b)
      reflect-key : ∀ {Γ} → Expr Γ (name Γ) → Expr Γ (name Γ)
      pulled-lambda : ∀ {Γ Δ} (a : Ty Γ) (b : Ty (Γ ▻ a)) (σ : Sub Δ Γ) →
        Expr (Γ ▻ a) b → Expr Δ (piT (pull a σ) (pull b (up σ a)))
      under : ∀ {Γ Δ a} → Expr Γ a → (σ : Sub Δ Γ) → Expr Δ (pull a σ)
      ascribed : ∀ {Γ a b} → a ≡ b → Expr Γ a → Expr Γ b
      apply-lam : ∀ {Γ a b} → Expr (Γ ▻ a) b → (u : Tm Γ a) → Expr Γ (pull b (single u))
      open-box : ∀ {Γ Δ a} → Expr Δ a → (σ : Sub Γ Δ) → Expr Γ (pull a σ)
      move-refl : ∀ {Γ a u} (b : Ty (Γ ▻ a)) → Expr Γ (pull b (single u)) → Expr Γ (pull b (single u))
      newest : ∀ {Γ Δ} (a : Ty Γ) (σ : Sub Δ Γ) → Expr Δ (pull a σ) → Expr Δ (pull a σ)
      choose-true : ∀ {Γ} (b : Ty (Γ ▻ bool Γ)) →
        Expr Γ (pull b (single (bit true))) → Expr Γ (pull b (single (bit false))) →
        Expr Γ (pull b (single (bit true)))
      choose-false : ∀ {Γ} (b : Ty (Γ ▻ bool Γ)) →
        Expr Γ (pull b (single (bit true))) → Expr Γ (pull b (single (bit false))) →
        Expr Γ (pull b (single (bit false)))

      first-pair : ∀ {Γ a} (b : Ty (Γ ▻ a)) (u : Expr Γ a) →
        Tm Γ (pull b (single (term u))) → Expr Γ a
      second-pair : ∀ {Γ a} (b : Ty (Γ ▻ a)) (u : Tm Γ a) →
        Expr Γ (pull b (single u)) → Expr Γ (pull b (single u))
      identity-inst : ∀ {Γ a} → Expr Γ a → Expr Γ a
      compose-inst : ∀ {Γ Δ Θ a} → Expr Γ a → (σ : Sub Δ Γ) (τ : Sub Θ Δ) →
        Expr Θ (pull a (comp σ τ))

    term (embed t) = t
    term (abstract-body e) = lam (term e)
    term (reflect-key e) = key (use (term e))
    term (pulled-lambda {Δ = Δ} a b σ e) =
      subst (Tm Δ) (pi-pull a b σ) (inst (lam (term e)) σ)
    term (under e σ) = inst (term e) σ
    term (ascribed p e) = R.cast p (term e)
    term (apply-lam e u) = app (lam (term e)) u
    term (open-box {Δ = Δ} e σ) = splice (box Δ (term e)) σ
    term (move-refl {u = u} b e) = move b (same u) (term e)
    term (newest {Δ = Δ} a σ e) =
      subst (Tm Δ) (project-type a σ (term e)) (inst var (pair-sub σ (term e)))
    term (choose-true b l r) = ifT b (bit true) (term l) (term r)
    term (choose-false b l r) = ifT b (bit false) (term l) (term r)

    term (first-pair b e v) = fstT (pair {b = b} (term e) v)
    term (second-pair {Γ = Γ} b u e) =
      subst (Tm Γ) (cong (λ t → pull b (single t)) (beta-fst {b = b} u (term e)))
            (sndT (pair {b = b} u (term e)))
    term (identity-inst {Γ = Γ} {a} e) = subst (Tm Γ) (ty-id a) (inst (term e) ident)
    term (compose-inst {Θ = Θ} {a} e σ τ) =
      subst (Tm Θ) (ty-comp a σ τ) (inst (inst (term e) σ) τ)

  Payload : (Γ : Con) → Key Γ → Type ℓ
  Payload Γ q = Expr Γ (reply q)

  normal : ∀ {Γ a} → Expr Γ a → Normal Γ a
  normal (embed t) = leaf t
  normal (abstract-body e) = lamN (normal e)
  normal (reflect-key e) = normal e
  normal (pulled-lambda a b σ e) = lamN (subN (normal e) (up σ a))
  normal (under e σ) = subN (normal e) σ
  normal (ascribed p e) = asN p (normal e)
  normal (apply-lam e u) = subN (normal e) (single u)
  normal (open-box e σ) = subN (normal e) σ
  normal (move-refl b e) = normal e
  normal (newest a σ e) = normal e
  normal (choose-true b l r) = normal l
  normal (choose-false b l r) = normal r

  normal (first-pair b e v) = normal e
  normal (second-pair b u e) = normal e
  normal (identity-inst e) = normal e
  normal (compose-inst e σ τ) = subN (normal e) (comp σ τ)

  sound : ∀ {Γ a} (e : Expr Γ a) → term e ≡ emit (normal e)
  sound (embed t) = refl
  sound (abstract-body e) = cong lam (sound e)
  sound (reflect-key e) = key-use (term e) ∙ sound e
  sound (pulled-lambda a b σ e) = fromPathP (inst-lam a b σ (term e))
                                ∙ cong (λ t → lam (inst t (up σ a))) (sound e)
  sound (under e σ) = cong (λ v → inst v σ) (sound e)
  sound (ascribed p e) = cong (R.cast p) (sound e)
  sound (apply-lam e u) = beta (term e) u ∙ cong (λ v → inst v (single u)) (sound e)
  sound (open-box e σ) = beta-splice (term e) σ ∙ cong (λ v → inst v σ) (sound e)
  sound (move-refl b e) = beta-move b (term e) ∙ sound e
  sound (newest a σ e) = fromPathP (inst-var a σ (term e)) ∙ sound e
  sound (choose-true b l r) = if-true b (term l) (term r) ∙ sound l
  sound (choose-false b l r) = if-false b (term l) (term r) ∙ sound r

  sound (first-pair b e v) = beta-fst {b = b} (term e) v ∙ sound e
  sound (second-pair b u e) = fromPathP (beta-snd {b = b} u (term e)) ∙ sound e
  sound (identity-inst e) = fromPathP (tm-id (term e)) ∙ sound e
  sound (compose-inst e σ τ) = fromPathP (tm-comp (term e) σ τ)
                             ∙ cong (λ t → inst t (comp σ τ)) (sound e)

  reify : ∀ {Γ a} → Normal Γ a → Expr Γ a
  reify (leaf t) = embed t
  reify (lamN n) = abstract-body (reify n)
  reify (subN n σ) = under (reify n) σ
  reify (asN p n) = ascribed p (reify n)

  fixed : ∀ {Γ a} (n : Normal Γ a) → normal (reify n) ≡ n
  fixed (leaf t) = refl
  fixed (lamN n) = cong lamN (fixed n)
  fixed (subN n σ) = cong (λ k → subN k σ) (fixed n)
  fixed (asN p n) = cong (asN p) (fixed n)

  pull-ticket : ∀ {Γ Δ q} → Payload Γ q → (σ : Sub Δ Γ) → Payload Δ (at q σ)
  pull-ticket {q = q} e σ = ascribed (reply-pull q σ) (under e σ)

  ticket-term : ∀ {Γ Δ q} (e : Payload Γ q) (σ : Sub Δ Γ) →
    term (pull-ticket e σ) ≡ R.ticket q σ (term e)
  ticket-term e σ = refl

  ticket-normal : ∀ {Γ Δ q} (e : Payload Γ q) (σ : Sub Δ Γ) →
    emit (normal (pull-ticket e σ)) ≡ R.ticket q σ (emit (normal e))
  ticket-normal e σ = refl

  -- The entire source equality commutes, including its points at intermediate
  -- times in the path. This also applies below a request via R.below.
  ticket-sound : ∀ {Γ Δ q} (e : Payload Γ q) (σ : Sub Δ Γ) →
    sound (pull-ticket e σ) ≡ cong (R.ticket q σ) (sound e)
  ticket-sound e σ = refl

  -- A substitution into a quoted reply and application of a dependent
  -- abstraction at the same argument compute to the very same relative
  -- normal form. The domain and reply may depend on the ascending telescope.
  beta-ticket : ∀ {Γ a q} → Payload (Γ ▻ a) q → (v : Tm Γ a) →
    Payload Γ (at q (single v))
  beta-ticket {q = q} e v = ascribed (reply-pull q (single v)) (apply-lam e v)

  splice-ticket : ∀ {Γ Δ q} → Payload Γ q → (σ : Sub Δ Γ) → Payload Δ (at q σ)
  splice-ticket {q = q} e σ = ascribed (reply-pull q σ) (open-box e σ)

  beta-splice-normal : ∀ {Γ a q} (e : Payload (Γ ▻ a) q) (v : Tm Γ a) →
    normal (beta-ticket e v) ≡ normal (splice-ticket e (single v))
  beta-splice-normal e v = refl

  -- A moving neutral has the whole clock as its index, with arbitrary
  -- dependent ticket evidence over it. Relative readback retains the line
  -- itself, including at intermediate points.
  embed-line : ∀ {Γ q q′} (p : q ≡ q′) {s : Tm Γ (reply q)} {t : Tm Γ (reply q′)} →
    PathP (λ i → Tm Γ (reply (p i))) s t → PathP (λ i → Payload Γ (p i)) (embed s) (embed t)
  embed-line p line i = embed (line i)

  clock-retained : ∀ {Γ q q′} (p : q ≡ q′) {s : Tm Γ (reply q)} {t : Tm Γ (reply q′)}
    (line : PathP (λ i → Tm Γ (reply (p i))) s t) →
    (λ i → emit (normal (embed-line p line i))) ≡ line
  clock-retained p line = refl

  -- The mapping cylinder freely adjoins exactly the normalization paths
  -- for this presentation. Written nodes and normal nodes are distinct
  -- constructors, so contracting a written normal creates no extra loop.
  data Presented (Γ : Con) (a : Ty Γ) : Type ℓ where
    written : Expr Γ a → Presented Γ a
    canonical : Normal Γ a → Presented Γ a
    contract : (e : Expr Γ a) → written e ≡ canonical (normal e)

  read : ∀ {Γ a} → Presented Γ a → Normal Γ a
  read (written e) = normal e
  read (canonical n) = n
  read (contract e i) = normal e

  realise : ∀ {Γ a} → Presented Γ a → Tm Γ a
  realise (written e) = term e
  realise (canonical n) = emit n
  realise (contract e i) = sound e i

  retract : ∀ {Γ a} (z : Presented Γ a) → canonical (read z) ≡ z
  retract (written e) j = contract e (~ j)
  retract (canonical n) = refl
  retract (contract e i) j = contract e (i ∨ ~ j)

  presentation : ∀ {Γ a} → Presented Γ a ≃ Normal Γ a
  presentation = isoToEquiv (iso read canonical (λ _ → refl) retract)

  normal-paths : ∀ {Γ a} (s t : Expr Γ a) →
    (written s ≡ written t) ≃ (normal s ≡ normal t)
  normal-paths s t = congEquiv presentation

  pull-presented : ∀ {Γ Δ q} → Presented Γ (reply q) → (σ : Sub Δ Γ) →
    Presented Δ (reply (at q σ))
  pull-presented (written e) σ = written (pull-ticket e σ)
  pull-presented {q = q} (canonical n) σ = canonical (asN (reply-pull q σ) (subN n σ))
  pull-presented (contract e i) σ = contract (pull-ticket e σ) i

  realise-pull : ∀ {Γ Δ q} (z : Presented Γ (reply q)) (σ : Sub Δ Γ) →
    realise (pull-presented z σ) ≡ R.ticket q σ (realise z)
  realise-pull (written e) σ = refl
  realise-pull (canonical n) σ = refl
  realise-pull (contract e i) σ = refl
