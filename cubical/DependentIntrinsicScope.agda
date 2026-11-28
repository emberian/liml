{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicScope where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥)
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaSubstitutions as N
import DependentIntrinsicTelescope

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
