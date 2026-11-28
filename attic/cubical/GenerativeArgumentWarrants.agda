{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeArgumentWarrants where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as A
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotationCheck as C
import GenerativeAnnotatedMap as M
import GenerativeAnnotationWarrants

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module R = GenerativeAnnotationWarrants.Model Key Ticket Answers using (Agree; expected; at-world; module W)
  module W = R.W
  module B = W.B
  module D = B.D

  private
    retag : ∀ {Γ a} {T : G.Tel Γ} {A B : G.Ty Γ a} {t : L.Term Γ a}
      (p : A ≡ B) (h k : G.Has T A t) → R.Agree h k → R.Agree (S.retag p h) (S.retag p k)
    retag {T = T} {A = A} {t = t} p h k same = J
      (λ A′ line → R.Agree (S.retag line h) (S.retag line k))
      (λ ρ η → cong (λ d → W.evalW d ρ η) (substRefl {B = λ A → G.Has T A t} h)
        ∙ same ρ η ∙ sym (cong (λ d → W.evalW d ρ η) (substRefl {B = λ A → G.Has T A t} k))) p

  slots : ∀ {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (m : M.Args Δ Γ)
    (V V′ : G.Valid T) (X X′ : G.Valid U) (h k : M.Paid T U m) →
    ∀ {a} (v : L.Var Γ a) → R.Agree (M.formMap m V X h v) (M.formMap m V′ X′ k v)
  slots M.noArgs G.rootV G.rootV X X′ _ _ ()
  slots {T = G.snoc T A} (M.entry m e) (G.snocV V f) (G.snocV V′ g) X X′ (p , h , eq) (q , k , eq′) L.vz =
    retag (sym (A.sub-ren L.wk (M.terms (M.entry m e)) A))
      (C.expected X F e (h , eq)) (C.expected X′ H e (k , eq′))
      (R.expected e X X′ F H (h , eq) (k , eq′))
    where
    F = S.substituteForm (M.formMap m V X p) f
    H = S.substituteForm (M.formMap m V′ X′ q) g
  slots {T = G.snoc T A} (M.entry m e) (G.snocV V f) (G.snocV V′ g) X X′ (p , _) (q , _) (L.vs v) =
    retag (sym (A.sub-ren L.wk (M.terms (M.entry m e)) (G.lookup T v)))
      (M.formMap m V X p v) (M.formMap m V′ X′ q v) (slots m V V′ X X′ p q v)

  -- Compare the actual declarations paid by a raw map at the receiving
  -- world. Different reconstructions of either endpoint telescope and its
  -- conversion receipts evaluate to the same higher-valued payment for
  -- every variable. No condition is imposed on other possible payments.
  at-world : ∀ {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (m : M.Args Δ Γ)
    (V V′ : G.Valid T) (X X′ : G.Valid U) (h k : M.Paid T U m)
    (δ : B.I.World (B.worlds U)) {a} (v : L.Var Γ a) →
    fst (B.authored X (M.formMap m V X h v)) δ ≡ fst (B.authored X′ (M.formMap m V′ X′ k v)) δ
  at-world m V V′ X X′ h k δ v = R.at-world
    {h = M.formMap m V X h v} {k = M.formMap m V′ X′ k v}
    X X′ (slots m V V′ X X′ h k v) δ
