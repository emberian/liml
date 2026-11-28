{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRetelescopeComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeContext as X
import GenerativeRetelescopeWarrants
import GenerativeWarrantInterpretation

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module R = GenerativeRetelescopeWarrants.Model K T Answers
  open R using (module B; module D; module E; module F; module W; back; authored-back)
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries)

  -- A cut can redeclare any handle more than once. The composite uses
  -- one path in the generated chart at each slot. The staged execution
  -- transports the same input warrant twice at that slot.
  back-compose : ∀ {Γ} {s t u : S.Tel Γ} (p : s X.≋ t) (q : t X.≋ u)
    (ρ : D.Env Γ) (η : W.WEnv u ρ) →
    Path (W.WEnv s ρ) (back (X.ctx-trans p q) ρ η) (back p ρ (back q ρ η))
  back-compose {Γ} p q ρ η i v = slot v i
    where
    w : F.H.C.World
    w = Γ , ρ
    env = F.H.context ρ
    route : ∀ {a} {A B : S.Ty Γ a} → A S.≅ B →
      Path (F.Graph w a) (F.tagged A env) (F.tagged B env)
    route e i = (λ v → B.convert-family e ρ v i) , F.conv e env i
    slot : ∀ {a} (v : L.Var Γ a) → back (X.ctx-trans p q) ρ η v ≡ back p ρ (back q ρ η) v
    slot {a} v = cong (λ e → subst at e (η v)) (F.graphSet w a _ _ cut (first ∙ next))
      ∙ substComposite at first next (η v)
      where
      at : F.Graph w a → Type ℓ
      at g = fst g (ρ v)
      cut = route (X.lookup-back (X.ctx-trans p q) v)
      first = route (X.lookup-back q v)
      next = route (X.lookup-back p v)

  same-map : ∀ {Γ} {s t : S.Tel Γ} (p q : s X.≋ t) (ρ : D.Env Γ) (η : W.WEnv t ρ) →
    Path (W.WEnv s ρ) (back p ρ η) (back q ρ η)
  same-map p q ρ η i v = transport (E.agrees (X.lookup-back p v) (X.lookup-back q v) ρ (ρ v) i) (η v)

  -- The equality compares observations of two independently rebuilt
  -- source programs on the same paid arriving environment.
  run-compose : ∀ {Γ a} {s t u : S.Tel Γ} {A : S.Ty Γ a} {k} (vs : S.Valid s) (vt : S.Valid t)
    (p : s X.≋ t) (q : t X.≋ u) (d : S.Has s A k) (ρ : D.Env Γ) (η : W.WEnv u ρ) →
    W.evalW (X.retelescopeHas vs (X.ctx-trans p q) d) ρ η ≡
    W.evalW (X.retelescopeHas vt q (X.retelescopeHas vs p d)) ρ η
  run-compose vs vt p q d ρ η = authored-back vs (X.ctx-trans p q) d ρ η
    ∙ cong (W.evalW d ρ) (back-compose p q ρ η)
    ∙ sym (authored-back vs p d ρ (back q ρ η))
    ∙ sym (authored-back vt q (X.retelescopeHas vs p d) ρ η)

  -- A verified computation can park at a converted key and change its
  -- scope before resuming. Its outer path still records the original
  -- equation between the authored terms.
  carry : ∀ {Γ a} {s t : S.Tel Γ} {A : S.Ty Γ a} {x y : L.Term Γ a}
    (V : S.Valid s) (p : s X.≋ t) {e : x L.≈ y} {h : S.Has s A x} {k : S.Has s A y} →
    Carries e h k → Carries e (X.retelescopeHas V p h) (X.retelescopeHas V p k)
  carry V p {h = h} {k} path ρ η = authored-back V p h ρ η
    ◁ path ρ (back p ρ η) ▷ sym (authored-back V p k ρ η)
