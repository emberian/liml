{-# OPTIONS --cubical --safe --guardedness #-}
module SourceInitiality where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_; equiv-proof)
open import Cubical.Foundations.HLevels using (Π-contractDom)
open import Cubical.Data.Bool.Base using (Bool)
import ResidentLanguage
import SourceEquations

-- The effect syntax is free relative to the given pure, intrinsically
-- typed expressions and their semantic indices. The recursive argument of
-- demand has its own telescope, which includes the actual typed answer.
module For {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X)
           (A : X → Type ℓ) where
  open ResidentLanguage.Machine X F gate hiding (Section)

  Motive : (m : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc m))
  Motive m = {G : Type ℓ} {Γ : Con G} {x : G → X} → Body Γ x A → Type m

  record Operations {m : Level} (D : Motive m) : Type (ℓ-max (ℓ-suc ℓ) m) where
    field
      at-finish : ∀ {G Γ x} {z : (g : G) → A (x g)} (t : Tm G (λ g → A (x g)) z)
                  → D (finish {Γ = Γ} {x = x} t)
      at-choose : ∀ {G Γ x} {v : G → Flag} (flag : Tm G (λ _ → Flag) v)
                  (arms : Bool → Body Γ x A) → ((v : Bool) → D (arms v))
                  → D (choose flag arms)
      at-demand : ∀ {G Γ x} {q : G → X} {u : (g : G) → F (gate (x g) (q g))}
                  {y : Σ G (λ g → F (q g)) → X}
                  (key : Tm G (λ _ → X) q) (permit : Tm G (λ g → F (gate (x g) (q g))) u)
                  (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y)
                  (k : Body (extend Γ (evidence key)) y A)
                  → D k → D (demand {x = x} key permit route k)

  module Displayed {m : Level} (D : Motive m) (op : Operations D) where
    open Operations op

    record Section : Type (ℓ-max (ℓ-suc ℓ) m) where
      field
        run : ∀ {G Γ x} (b : Body {G} Γ x A) → D b
        finishes : ∀ {G Γ x} {z : (g : G) → A (x g)} (t : Tm G (λ g → A (x g)) z)
                  → run (finish {Γ = Γ} {x = x} t) ≡ at-finish t
        chooses : ∀ {G Γ x} {v : G → Flag} (flag : Tm G (λ _ → Flag) v)
                  (arms : Bool → Body Γ x A)
                  → run (choose flag arms) ≡ at-choose flag arms (λ v → run (arms v))
        demands : ∀ {G Γ x} {q : G → X} {u : (g : G) → F (gate (x g) (q g))}
                  {y : Σ G (λ g → F (q g)) → X}
                  (key : Tm G (λ _ → X) q) (permit : Tm G (λ g → F (gate (x g) (q g))) u)
                  (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y)
                  (k : Body (extend Γ (evidence key)) y A)
                  → run (demand {x = x} key permit route k) ≡ at-demand key permit route k (run k)
    open Section

    elim : ∀ {G Γ x} (b : Body {G} Γ x A) → D b
    elim (finish t) = at-finish t
    elim (choose flag arms) = at-choose flag arms (λ v → elim (arms v))
    elim (demand key permit route k) = at-demand key permit route k (elim k)

    canonical : Section
    run canonical = elim
    finishes canonical t = refl
    chooses canonical flag arms = refl
    demands canonical key permit route k = refl

    module _ (morphism : Section) where
      compare : ∀ {G Γ x} (b : Body {G} Γ x A) → run morphism b ≡ elim b
      compare (finish t) = finishes morphism t
      compare (choose flag arms) i =
        compPath-filler (chooses morphism flag arms)
          (λ j → at-choose flag arms (λ v → compare (arms v) j)) i i
      compare (demand key permit route k) i =
        compPath-filler (demands morphism key permit route k)
          (λ j → at-demand key permit route k (compare k j)) i i

      -- Each computation path moves with run. The faces below reduce to
      -- the original proof at i0 and to the canonical beta proof at i1.
      coherence : morphism ≡ canonical
      run (coherence i) b = compare b i
      finishes (coherence i) t j = finishes morphism t (i ∨ j)
      chooses (coherence i) flag arms j =
        compPath-filler (chooses morphism flag arms)
          (λ h → at-choose flag arms (λ v → compare (arms v) h)) i (i ∨ j)
      demands (coherence i) key permit route k j =
        compPath-filler (demands morphism key permit route k)
          (λ h → at-demand key permit route k (compare k h)) i (i ∨ j)

    displayed-source-initial : isContr Section
    displayed-source-initial = canonical , λ m → sym (coherence m)

  Evaluated : Motive ℓ
  Evaluated {G} {x = x} _ = (g : G) → P.Program A (x g)

  evaluating : Operations Evaluated
  Operations.at-finish evaluating t g = P.ret (meaning t g)
  Operations.at-choose evaluating flag arms k g = k (lower (meaning flag g)) g
  Operations.at-demand evaluating key permit route k continue g =
    P.call (meaning key g , meaning permit g , (λ v → meaning route (g , v)))
           (λ v → continue (g , v))

  module Eval = Displayed Evaluated evaluating

  evaluator : Eval.Section
  Eval.Section.run evaluator = denote
  Eval.Section.finishes evaluator t = refl
  Eval.Section.chooses evaluator flag arms = refl
  Eval.Section.demands evaluator key permit route k = refl

  -- Contract the space to the existing source denotation itself, including
  -- its three computation laws and the reply binder at the extended context.
  denote-initial : isContr Eval.Section
  denote-initial = evaluator , λ m → Eval.coherence evaluator ∙ sym (Eval.coherence m)

  -- A law may itself carry higher data. Fix its particular proof at
  -- denote. Its coherent extensions to all evaluators form a contractible
  -- space; dropping that boundary could leave many distinct proofs.
  Extensions : ∀ {j} (L : Eval.Section → Type j) → L evaluator → Type (ℓ-max (ℓ-suc ℓ) j)
  Extensions L at-denote = Σ[ all ∈ ((m : Eval.Section) → L m) ] (all evaluator ≡ at-denote)

  extension-unique : ∀ {j} (L : Eval.Section → Type j) (at-denote : L evaluator)
    → isContr (Extensions L at-denote)
  extension-unique L at-denote =
    equiv-proof (snd (Π-contractDom {B = L} denote-initial)) at-denote

  Natural : Eval.Section → Type (ℓ-suc ℓ)
  Natural m = ∀ {G D Γ x} {Δ : Con D} {s : D → G}
    (b : Body Γ x A) (σ : Sub D G s) (d : D)
    → Eval.Section.run m (specialiseBody {Δ = Δ} b σ) d ≡ Eval.Section.run m b (s d)

  denote-natural : Natural evaluator
  denote-natural {Δ = Δ} b σ d = specialise-sound {Δ = Δ} b σ d

  -- Fixing the exact substitution witness distinguishes extension of a
  -- law from freely choosing unrelated naturality squares at each model.
  substitution-extension : isContr (Extensions Natural denote-natural)
  substitution-extension = extension-unique Natural denote-natural

  module Eq = SourceEquations.Laws X F gate

  -- At demand, an equality of operation labels may change the very type
  -- of a continuation's reply. A boundary includes the path of open
  -- continuations over that label path. Its equivalence with observed
  -- demand paths extends coherently to every constructor interpreter.
  DemandLaw : Eval.Section → Type (ℓ-suc ℓ)
  DemandLaw m = ∀ {G Γ x} (d d′ : Eq.Request {G} {Γ} {x} {A}) (g : G) →
    Eq.Boundary d d′ g ≃ (Eval.Section.run m (Eq.asking d) g ≡ Eval.Section.run m (Eq.asking d′) g)

  denote-demand : DemandLaw evaluator
  denote-demand d d′ g = Eq.demand-paths d d′ g

  demand-extension : isContr (Extensions DemandLaw denote-demand)
  demand-extension = extension-unique DemandLaw denote-demand

  FinishConversion : Eval.Section → Type (ℓ-suc ℓ)
  FinishConversion m = ∀ {G} (Γ : Con G) (x : G → X) {u v : (g : G) → A (x g)}
    {t : Tm G (λ g → A (x g)) u} {t′ : Tm G _ v}
    → Conv G t t′ → (g : G)
    → Eval.Section.run m (finish {Γ = Γ} {x = x} t) g ≡ Eval.Section.run m (finish {Γ = Γ} t′) g

  denote-conversion : FinishConversion evaluator
  denote-conversion Γ x e g = Eq.finish-conv {Γ = Γ} {x = x} {A = A} e g

  conversion-extension : isContr (Extensions FinishConversion denote-conversion)
  conversion-extension = extension-unique FinishConversion denote-conversion
