{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingPrograms where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; secEq)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×)
open import ConversionSyntaxEditing using (Script; stop; inspect)
import ConversionSyntaxEditing

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  module M = E.M
  open M using (Con; Body; Tm; Sub; Flag; extend; evidence; choose; demand)
  open E using (Doc; Fill; Image; cut; reclose)

  data Sort : Type (ℓ-suc ℓ) where
    one : Sort
    both : Sort → Sort → Sort
    source : ∀ {G} (Γ : Con G) → (G → X) → (X → Type ℓ) → Sort

  Value : Sort → Type (ℓ-suc ℓ)
  Value one = Unit*
  Value (both l r) = Value l × Value r
  Value (source Γ x A) = Body Γ x A

  slots : ∀ {G} {Γ : Con G} {x A s} → Doc Γ x A s → Sort
  slots {Γ = Γ} {x} {A} E.hole = source Γ x A
  slots (E.end _) = one
  slots (E.fork _ l r) = both (slots l) (slots r)
  slots (E.ask _ _ _ k) = slots k

  layout : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → Fill d ≃ Value (slots d)
  layout E.hole = idEquiv _
  layout (E.end _) = idEquiv _
  layout (E.fork _ l r) = ≃-× (layout l) (layout r)
  layout (E.ask _ _ _ k) = layout k

  -- Code contains object terms, substitutions, and source bodies. The
  -- demand instruction consumes its next body under the new lexical binder.
  data Edit : Sort → Sort → Type (ℓ-suc ℓ) where
    keep : ∀ {a} → Edit a a
    discard : ∀ {a} → Edit a one
    first : ∀ {a b} → Edit (both a b) a
    second : ∀ {a b} → Edit (both a b) b
    pair : ∀ {a b c} → Edit a b → Edit a c → Edit a (both b c)
    then-do : ∀ {a b c} → Edit a b → Edit b c → Edit a c
    literal : ∀ {a G} {Γ : Con G} {x A} → Body Γ x A → Edit a (source Γ x A)
    specialize : ∀ {G H} {Γ : Con G} {Δ : Con H} {x A σ} →
      Sub H G σ → Edit (source Γ x A) (source Δ (λ h → x (σ h)) A)
    branch : ∀ {a G} {Γ : Con G} {x A b} →
      Tm G (λ _ → Flag) b → Edit a (source Γ x A) → Edit a (source Γ x A) → Edit a (source Γ x A)
    request : ∀ {a G} {Γ : Con G} {x A q w y} →
      (key : Tm G (λ _ → X) q) → Tm G (λ g → F (gate (x g) (q g))) w →
      Tm (Σ G (λ g → F (q g))) (λ _ → X) y →
      Edit a (source (extend Γ (evidence key)) y A) → Edit a (source Γ x A)

  run : ∀ {a b} → Edit a b → Value a → Value b
  run keep v = v
  run discard v = tt*
  run first v = fst v
  run second v = snd v
  run (pair l r) v = run l v , run r v
  run (then-do a b) v = run b (run a v)
  run (literal b) v = b
  run (specialize {Δ = Δ} σ) v = M.specialiseBody {Δ = Δ} v σ
  run (branch f l r) v = choose f (λ { true → run l v ; false → run r v })
  run (request q w y k) v = demand q w y (run k v)

  compile : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → Edit (slots d) (source Γ x A)
  compile E.hole = keep
  compile (E.end t) = literal (M.finish t)
  compile (E.fork f l r) = branch f (then-do first (compile l)) (then-do second (compile r))
  compile (E.ask q w y k) = request q w y (compile k)

  rebuilds : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) (u : Fill d) →
    run (compile d) (fst (layout d) u) ≡ reclose d u
  rebuilds E.hole u = refl
  rebuilds (E.end _) u = refl
  rebuilds (E.fork f l r) (u , v) = cong (choose f)
    (funExt (λ { true → rebuilds l u ; false → rebuilds r v }))
  rebuilds (E.ask q w y k) u = cong (demand q w y) (rebuilds k u)

  reopen : ∀ {G} {Γ : Con G} {x A} (s : Script) (b : Body Γ x A) →
    let d = fst (cut s b) in run (compile d) (fst (layout d) (snd (cut s b))) ≡ b
  reopen s b = rebuilds (fst (cut s b)) (snd (cut s b)) ∙ E.reclose-cut s b

  module Patch {G H} {Γ : Con G} {Δ : Con H} {x y A B s t}
      (old : Doc Γ x A s) (new : Doc Δ y B t) (p : Edit (slots old) (slots new)) where
    residual : Fill old → Fill new
    residual u = invEq (layout new) (run p (fst (layout old) u))

    install : Fill old → Body Δ y B
    install u = run (then-do p (compile new)) (fst (layout old) u)

    reread : (u : Fill old) → cut t (install u) ≡ (new , residual u)
    reread u = cong (cut t) (cong (run (compile new))
      (sym (secEq (layout new) (run p (fst (layout old) u)))) ∙ rebuilds new (residual u))
      ∙ E.cut-reclose new (residual u)

  -- Between two passes a receiver can discard the first editor's internal
  -- data and read back its actual source output. The receiver uses the path
  -- of the recovered document to retype the extracted residuals.
  module Pipeline {G H I} {Γ : Con G} {Δ : Con H} {Θ : Con I} {x y z A B C s t v}
      (d : Doc Γ x A s) (e : Doc Δ y B t) (f : Doc Θ z C v)
      (p : Edit (slots d) (slots e)) (q : Edit (slots e) (slots f)) where
    module Before = Patch d e p
    module After = Patch e f q
    module Fused = Patch d f (then-do p q)

    recover : Fill d → Fill e
    recover u = subst Fill (cong fst (Before.reread u))
      (snd (cut t (Before.install u)))

    recovered : (u : Fill d) → recover u ≡ Before.residual u
    recovered u = fromPathP {A = λ i → Fill (fst (Before.reread u i))}
      (λ i → snd (Before.reread u i))

    fused-restart : (u : Fill d) → Fused.install u ≡ After.install (recover u)
    fused-restart u =
      cong (λ a → run (compile f) (run q a))
        (sym (secEq (layout e) (run p (fst (layout d) u))))
      ∙ cong After.install (sym (recovered u))
