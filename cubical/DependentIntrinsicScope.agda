{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicScope where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
open import Cubical.Data.Empty using (⊥)
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaSubstitutions as N
import DependentIntrinsicTelescope
import DependentInterfaceNormalization
import DependentIntrinsicArityThinning

-- Recover the actual program over only the declarations written after the
-- seed cut. Its normal code embeds into the semantic scope by the same
-- renaming, even for a proof transported along a path of recorded telescopes.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module P = DependentIntrinsicTelescope.Model K T Answers

  written : P.Tel → L.Ctx
  written (P.seed Ω) = L.∅
  written (P.child t {a} F) = written t L.▻ a

  include : (t : P.Tel) → L.Ren (written t) (P.scope t)
  include (P.seed Ω) ()
  include (P.child t F) = L.liftR (include t)

  program : ∀ {t a} {A : P.I.Family (P.cut t) a} {x} →
    P.Expr t A x → L.Term (written t) a
  program (P.top F) = L.var L.vz
  program (P.wk F e) = L.rename L.wk (program e)
  program (P.lam F e) = L.lam (program e)
  program (P.app F H e x) = L.app (program e) (program x)
  program (P.pair F H x y) = L.pairT (program x) (program y)
  program (P.first F z) = L.firstT (program z)
  program (P.second F H z) = L.secondT (program z)

  reconstruct : ∀ {t a} {A : P.I.Family (P.cut t) a} {x} →
    (e : P.Expr t A x) → L.rename (include t) (program e) ≡ fst x
  reconstruct (P.top F) = refl
  reconstruct (P.wk {t} F e) = St.wk-natural (include t) (program e) ∙ cong (L.rename L.wk) (reconstruct e)
  reconstruct (P.lam F e) = cong L.lam (reconstruct e)
  reconstruct (P.app F H e x) = cong₂ L.app (reconstruct e) (reconstruct x)
  reconstruct (P.pair F H x y) = cong₂ L.pairT (reconstruct x) (reconstruct y)
  reconstruct (P.first F z) = cong L.firstT (reconstruct z)
  reconstruct (P.second F H z) = cong L.secondT (reconstruct z)

  normalized-scope : ∀ {t a} {A : P.I.Family (P.cut t) a} {x} →
    (e : P.Expr t A x) → L.nf (fst x) ≡ L.renNf (include t) (L.nf (program e))
  normalized-scope {t} e = cong L.nf (sym (reconstruct e)) ∙ N.normalize-rename (include t) (program e)

  private
    no-head : ∀ {a} → L.Ne L.∅ a → ⊥
    no-head (L.head ())
    no-head (n L.· _) = no-head n
    no-head (L.firstN n) = no-head n
    no-head (L.secondN n) = no-head n

  no-key-at-seed : ∀ {Γ} (Ω : P.I.Context Γ) {A : P.I.Family Ω L.key} {x} → P.Expr (P.seed Ω) A x → ⊥
  no-key-at-seed Ω e with L.nf (program e)
  ... | L.atomK n = no-head n

  -- A compact cut keeps the whole world and its live evidence. Arity lookup
  -- exposes only the authored slots. Families depending on host context,
  -- including hidden values and paths in that context, still typecheck.
  compact-cut : (t : P.Tel) → P.I.Context (written t)
  compact-cut t = P.I.context (P.I.World (P.cut t))
    (λ γ → P.I.D.renEnv (include t) (P.I.env (P.cut t) γ))

  module Compile {t a} (A : P.I.Family (P.cut t) a) where
    module Norm = DependentInterfaceNormalization.Model K T
    module Full = Norm.At (P.cut t) A
    module Small = Norm.At (compact-cut t) A

    environment-path : ∀ {x} (e : P.Expr t A x) (γ : P.I.World (P.cut t)) →
      P.I.D.eval (fst x) (P.I.env (P.cut t) γ) ≡
      P.I.D.eval (program e) (P.I.env (compact-cut t) γ)
    environment-path e γ = cong (λ s → P.I.D.eval s (P.I.env (P.cut t) γ)) (sym (reconstruct e))
      ∙ P.I.D.rename-eval (include t) (program e) (P.I.env (P.cut t) γ)

    witnessed : ∀ {x} → P.Expr t A x → Small.Raw
    witnessed {x} e = program e , λ γ → subst (A γ) (environment-path e γ) (snd x γ)

    executes : ∀ {x} (e : P.Expr t A x) → Full.observe x ≡ Small.observe (witnessed e)
    executes {x} e i γ = environment-path e γ i , subst-filler (A γ) (environment-path e γ) (snd x γ) i

    readback : ∀ {x} → P.Expr t A x → Small.Normal
    readback e = Small.normalize (witnessed e)

    normal-code : ∀ {x} (e : P.Expr t A x) →
      fst (Full.normalize x) ≡ L.renNf (include t) (fst (readback e))
    normal-code = normalized-scope

    normal-executes : ∀ {x} (e : P.Expr t A x) → Full.observe (Full.emit (Full.normalize x)) ≡
      Small.observe (Small.emit (readback e))
    normal-executes {x} e = sym (Full.observes x) ∙ executes e ∙ Small.observes (witnessed e)

    module Thin = DependentIntrinsicArityThinning.Model.Along K T (include t) (P.cut t) A

    -- Reinstalling the compact arities into the original context recovers
    -- the exact normal package, including its warrant at every world.
    reinstall : ∀ {x} (e : P.Expr t A x) → x ≡ Thin.expand (witnessed e)
    reinstall {x} e = (λ i → q i , λ γ → subst-filler (A γ) (s γ) (snd x γ) i)
      ∙ cong (L.rename (include t) (program e) ,_) (funExt λ γ → sym
        (cong (subst (A γ) (sym (r γ))) (substComposite (A γ) (s γ) (r γ) (snd x γ))
         ∙ subst⁻Subst (A γ) (r γ) (subst (A γ) (s γ) (snd x γ))))
      where
      q : fst x ≡ L.rename (include t) (program e)
      q = sym (reconstruct e)
      s : (γ : P.I.World (P.cut t)) → P.I.D.eval (fst x) (P.I.env (P.cut t) γ)
        ≡ P.I.D.eval (L.rename (include t) (program e)) (P.I.env (P.cut t) γ)
      s γ = cong (λ u → P.I.D.eval u (P.I.env (P.cut t) γ)) q
      r : (γ : P.I.World (P.cut t)) → P.I.D.eval (L.rename (include t) (program e)) (P.I.env (P.cut t) γ)
        ≡ P.I.D.eval (program e) (P.I.env (compact-cut t) γ)
      r γ = P.I.D.rename-eval (include t) (program e) (P.I.env (P.cut t) γ)

    normal-reinstall : ∀ {x} (e : P.Expr t A x) → Full.normalize x ≡ Thin.normal (readback e)
    normal-reinstall e = cong Full.normalize (reinstall e) ∙ Thin.commutes (witnessed e)
