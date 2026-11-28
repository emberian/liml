{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCapturedExecution where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import PureLambdaSyntax as L
import PureLambdaDenotation
import DependentInterface
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeEmbedding
import GenerativeWarrants
import GenerativeStoreCompleteness
import GenerativeEnvironmentStore
import GenerativeEnvironmentComposition
import GenerativeWarrantStructural
import GenerativeSubstitutionDispatch

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module B = GenerativeEmbedding.Model K T Answers using (worlds; El; authored; variables; sub-family)
  private module I = DependentInterface.Model K T using (World; env)
  private module D = PureLambdaDenotation.Model K T using (Env; eval; subEnv; substitution)
  private module W = GenerativeWarrants.Model K T Answers using (WEnv; evalW; read-term)
  private module S = GenerativeEnvironmentStore.Model K T Answers using (present)
  private module C = GenerativeStoreCompleteness.Model K T Answers using (present-reads)
  private module E = GenerativeEnvironmentComposition.Model K T Answers using (write; write-paid)
  private module R = GenerativeWarrantStructural.Model K T Answers using (substW)
  private module V = GenerativeSubstitutionDispatch.Model K T Answers using (Dispatch; authored; realize)

  module At {Δ} {u : G.Tel Δ} (v : G.Valid u) (ω : I.World (B.worlds u)) where
    δ : D.Env Δ
    δ = I.env (B.worlds u) ω

    captured : W.WEnv u δ
    captured = snd (fst (S.present u) ω)

    -- A variable store opened from the captured legacy world computes its
    -- exact resident warrant at every type, including function and pair types.
    reads : ∀ {a} {A : G.Ty Δ a} {t : L.Term Δ a} (d : G.Has u A t) →
      fst (B.authored v d) ω ≡ W.evalW {s = u} d δ captured
    reads d = W.read-term d (B.variables v) ω ∙
      cong (W.evalW {s = u} d δ) (λ i x → snd (C.present-reads v ω (~ i)) x)

    -- Compare the result of rechecking and running the physically inlined
    -- term with the original body running on the executed environment map.
    replays : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a}
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (d : G.Has s A t) →
      PathP (λ i → B.sub-family σ A δ (D.subEnv σ δ) (λ _ → refl) (D.substitution σ t δ i) i)
        (fst (B.authored v (Z.substituteHas {T = s} {u} fit d)) ω)
        (W.evalW d (D.subEnv σ δ) (E.write {s = s} {u} σ fit δ captured))
    replays {s = s} {A} {t} σ fit d = reads (Z.substituteHas {T = s} {u} fit d) ◁
      subst (λ h → PathP (λ i → B.sub-family σ A δ (D.subEnv σ δ) (λ _ → refl) (h i) i)
        (W.evalW {s = u} (Z.substituteHas {T = s} {u} fit d) δ captured)
        (W.evalW {s = s} d (D.subEnv σ δ) (E.write {s = s} {u} σ fit δ captured)))
        (sym (rUnit (D.substitution σ t δ)))
        (R.substW {s = s} {u} σ fit d δ captured (D.subEnv σ δ)
          (E.write {s = s} {u} σ fit δ captured) (λ _ → refl) (E.write-paid {s = s} {u} σ fit δ captured))

  module Slots {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (v : G.Valid u)
    (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) where
    opened : V.Dispatch s (B.worlds u)
    opened = σ , (λ w x → W.evalW {s = u} (fit x) (At.δ v w) (At.captured v w))

    agrees : V.authored {T = s} {U = u} v fit ≡ opened
    agrees i = σ , (λ w x → At.reads v w (fit x) i)

    -- This comparison is of the whole classified map, including the
    -- world chosen at every cut and the evidence that its environment tracks.
    same-map : V.realize {T = s} {Ω = B.worlds u} (V.authored {T = s} {U = u} v fit) ≡
      V.realize {T = s} {Ω = B.worlds u} opened
    same-map = cong (V.realize {T = s} {Ω = B.worlds u}) agrees
