{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRetelescopeWarrants where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→SquareP)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeContext as X
import GenerativeTelescopeSubstitution as Z
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeAtCoherence
import GenerativeConversionCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = B.D
  module F = GenerativeFamilyChart.Model K T Answers
  module U = GenerativeAtCoherence.Model K T Answers
  module E = GenerativeConversionCoherence.Model K T Answers

  back : ∀ {Γ} {s t : S.Tel Γ} → s X.≋ t → (ρ : D.Env Γ) → W.WEnv t ρ → W.WEnv s ρ
  back p ρ η v = transport (B.convert-family (X.lookup-back p v) ρ (ρ v)) (η v)

  kept : ∀ {Γ a} {A : S.Ty Γ a} (q : A S.≅ A) (ρ : D.Env Γ) (v : D.Val a) (h : B.El A ρ v) →
    transport (B.convert-family q ρ v) h ≡ h
  kept q ρ v h = cong (λ e → transport e h) (E.loop q ρ v) ∙ transportRefl h

  back-identity : ∀ {Γ} (s : S.Tel Γ) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    Path (W.WEnv s ρ) (back (X.ctx-refl s) ρ η) η
  back-identity s ρ η i v = kept (X.lookup-back (X.ctx-refl s) v) ρ (ρ v) (η v) i

  private
    -- Every new extension supplies a name for the new semantic argument,
    -- even at a higher type. The frame of the argument stays fixed while
    -- we compare conversion before and after weakening.
    wk-cast : ∀ {Γ a b} {A A′ : S.Ty Γ a} (q : A S.≅ A′) (ρ : D.Env Γ) (x : D.Val b)
      (v : D.Val a) (h : B.El A ρ v) →
      transport (B.convert-family (C.ren-eq L.wk q) (D.extend ρ x) v)
        (transport (sym (W.wkLine A ρ x v)) h) ≡
      transport (sym (W.wkLine A′ ρ x v)) (transport (B.convert-family q ρ v) h)
    wk-cast {Γ} {a} {b} {A} {A′} q ρ x v h =
      fromPathP {A = λ j → square i0 j} λ j →
        transport (λ i → square (~ i) j) (transport-filler (λ j → square i1 j) h j)
      where
      w : F.H.C.World
      w = (Γ L.▻ b) , D.extend ρ x
      env : F.G.Env⁺ w ρ
      env z = F.H.context (D.extend ρ x) (L.vs z)
      arg : F.G.P w b x
      arg = F.H.context (D.extend ρ x) L.vz
      δ : F.G.Env⁺ w (D.extend ρ x)
      δ = F.G.extend⁺ env arg
      graph = isSet→SquareP (λ _ _ → F.graphSet w a)
        (λ j → (λ v → B.convert-family (C.ren-eq L.wk q) (D.extend ρ x) v j) , F.conv (C.ren-eq L.wk q) δ j)
        (λ j → (λ v → B.convert-family q ρ v j) , F.conv q env j)
        (U.wk-edge A env x arg) (U.wk-edge A′ env x arg)
      square : I → I → Type ℓ
      square i j = fst (graph i j) v

  back-extend : ∀ {Γ a} {s t : S.Tel Γ} {A A′ : S.Ty Γ a} (p : s X.≋ t) (q : A S.≅ A′)
    {ρ : D.Env Γ} {x : D.Val a} (η : W.WEnv t ρ) (w : B.El A′ ρ x) →
    Path (W.WEnv (S.snoc s A) (D.extend ρ x))
      (back (X.same-snoc p q) (D.extend ρ x) (W.extendW η w))
      (W.extendW (back p ρ η) (transport (B.convert-family (C.eq-sym q) ρ x) w))
  back-extend {A = A} {A′} p q {ρ} {x} η w i v = edge v i
    where
    edge : ∀ {a} (v : L.Var _ a) →
      back (X.same-snoc p q) (D.extend ρ x) (W.extendW η w) v ≡
      W.extendW (back p ρ η) (transport (B.convert-family (C.eq-sym q) ρ x) w) v
    edge L.vz = wk-cast (C.eq-sym q) ρ x x w
    edge (L.vs v) = wk-cast (X.lookup-back p v) ρ x (ρ v) (η v)

  private
    back-under : ∀ {Γ a} {s t : S.Tel Γ} {A : S.Ty Γ a} (p : s X.≋ t)
      {ρ : D.Env Γ} {x : D.Val a} (η : W.WEnv t ρ) (w : B.El A ρ x) →
      Path (W.WEnv (S.snoc s A) (D.extend ρ x))
        (back (X.under p) (D.extend ρ x) (W.extendW η w)) (W.extendW (back p ρ η) w)
    back-under {A = A} p {ρ} {x} η w =
      back-extend p (C.eq-refl A) η w
      ∙ cong (W.extendW (back p ρ η)) (kept (C.eq-sym (C.eq-refl A)) ρ x w)

  authored-back : ∀ {Γ a} {s t : S.Tel Γ} {A : S.Ty Γ a} {u}
    (V : S.Valid s) (p : s X.≋ t) (d : S.Has s A u) (ρ : D.Env Γ) (η : W.WEnv t ρ) →
    W.evalW (X.retelescopeHas V p d) ρ η ≡ W.evalW d ρ (back p ρ η)
  authored-back V p (S.var v) ρ η = refl
  authored-back V p (S.lam A d) ρ η = funExt λ x → funExt λ h →
    authored-back (S.snocV V A) (X.under p) d (D.extend ρ x) (W.extendW η h)
    ∙ cong (W.evalW d (D.extend ρ x)) (back-under p η h)
  authored-back V p (S.app {B = F} {f = f} {x} F₀ h k) ρ η i =
    transport (sym (W.atLine F x ρ (D.eval f ρ (D.eval x ρ))))
      (authored-back V p h ρ η i (D.eval x ρ) (authored-back V p k ρ η i))
  authored-back V p (S.pair {B = F} {x} {y} F₀ h k) ρ η i =
    authored-back V p h ρ η i , transport (W.atLine F x ρ (D.eval y ρ)) (authored-back V p k ρ η i)
  authored-back V p (S.first A h) ρ η i = fst (authored-back V p h ρ η i)
  authored-back V p (S.second {B = F} {p = t} A F₀ h) ρ η i =
    transport (sym (W.atLine F (L.firstT t) ρ (snd (D.eval t ρ)))) (snd (authored-back V p h ρ η i))
  authored-back V p (S.conv {t = t} q A h) ρ η i =
    transport (B.convert-family q ρ (D.eval t ρ)) (authored-back V p h ρ η i)

  -- Run the re-declared callback at an arriving world. Its observation
  -- equals the lexical callback run with the same incoming value and
  -- the particular incoming warrant transported back through the binder.
  callback : ∀ {Γ a b} {s : S.Tel Γ} {A A′ : S.Ty Γ a} {F : S.Ty (Γ L.▻ a) b} {t}
    (V : S.Valid s) (old : S.Form s A) (new : S.Form s A′) (q : A S.≅ A′)
    (d : S.Has (S.snoc s A) F t) (γ : B.I.World (B.worlds s)) (v : D.Val a)
    (w : B.El A′ (B.I.env (B.worlds s) γ) v) →
    fst (B.authored (S.snocV V new) (X.retelescopeHas (S.snocV V old) (X.same-snoc (X.ctx-refl s) q) d)) (γ , v , w) ≡
    fst (B.authored (S.snocV V old) d)
      (γ , v , transport (B.convert-family (C.eq-sym q) (B.I.env (B.worlds s) γ) v) w)
  callback {Γ} {s = s} {A} {A′} V old new q d γ v w =
    W.read-term moved (B.variables (S.snocV V new)) (γ , v , w)
    ∙ authored-back (S.snocV V old) p d (D.extend ρ v) (W.read-vars {s = S.snoc s A′} (B.variables (S.snocV V new)) (γ , v , w))
    ∙ cong (W.evalW d (D.extend ρ v)) arrived
    ∙ sym (W.read-term d (B.variables (S.snocV V old)) (γ , v , old-w))
    where
    ρ : D.Env Γ
    ρ = B.I.env (B.worlds s) γ
    old-w = transport (B.convert-family (C.eq-sym q) ρ v) w
    ν : B.Variables s
    ν = B.variables V
    η : W.WEnv s ρ
    η = W.read-vars {s = s} ν γ
    p = X.same-snoc (X.ctx-refl s) q
    moved = X.retelescopeHas (S.snocV V old) p d
    arrived = cong (back p (D.extend ρ v)) (W.read-enter {s = s} {A′} ν (B.formed ν new) γ v w)
      ∙ back-extend (X.ctx-refl s) q η w
      ∙ cong {A = W.WEnv s ρ} {B = λ _ → W.WEnv (S.snoc s A) (D.extend ρ v)} (λ h → W.extendW {s = s} {A} {ρ} {v} h old-w) (back-identity s ρ η)
      ∙ sym (W.read-enter {s = s} {A} ν (B.formed ν old) γ v old-w)
