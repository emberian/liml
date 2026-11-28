{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantReadback where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import PureLambdaDirected as P
import PureLambdaSoundness as N
import PureLambdaFullCoherence
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeReadback as R
import GenerativeWarrantInterpretation
import GenerativeWarrantCongruence
import DependentInterfaceNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  open GenerativeWarrantInterpretation.Model K T Answers using (Carries; carry-chain; carry-conv; carry-lam; carry-first; module W; module B; module D)
  open GenerativeWarrantCongruence.Model K T Answers using (carry-app; carry-pair; carry-second)
  open PureLambdaFullCoherence.Model K T using (all-derivations)
  open DependentInterfaceNormalization.Model K T using () renaming (module At to Interface)

  record Generators : Type ℓ where
    field
      beta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {body x}
        (V : G.Valid s) (formed : G.Form (G.snoc s A) F)
        (h : G.Has s (G.pi A F) (L.lam body)) (k : G.Has s A x) →
        Carries (L.eq-beta body x) (G.app formed h k) (R.apply-body V h k)

      first-beta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {x y}
        (V : G.Valid s) (formed : G.Form s A) (h : G.Has s (G.sigma A F) (L.pairT x y)) →
        Carries (L.eq-beta-first x y) (G.first formed h) (R.take-first V h)

      second-beta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ a} {F : G.Ty (Γ L.▻ a) b} {x y}
        (V : G.Valid s) (domain : G.Form s A) (formed : G.Form (G.snoc s A) F)
        (h : G.Has s (G.sigma A F) (L.pairT x y)) →
        Carries (L.eq-beta-second x y) (G.second domain formed h) (R.take-second V h)

      function-eta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ (a L.⇒ b)} {f}
        (V : G.Valid s) (h : G.Has s A f) → Carries (L.eq-eta f) h (R.function-eta V h)

      pair-eta : ∀ {Γ a b} {s : G.Tel Γ} {A : G.Ty Γ (a L.⊗ b)} {p}
        (V : G.Valid s) (h : G.Has s A p) → Carries (L.eq-eta-pair p) h (R.pair-eta V h)

  module Verified (laws : Generators) where
    private
      module Laws = Generators laws

    forward : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t u} (V : G.Valid s)
      (e : P.Step t u) (h : G.Has s A t) → Carries (P.equation e) h (R.preserves V e h)
    forward V P.stay h ρ η = refl
    forward V (P.chain e d) h = carry-chain {e = P.equation e} {d = P.equation d}
      {h = h} {k = R.preserves V e h} {l = R.preserves V d (R.preserves V e h)}
      (forward V e h) (forward V d (R.preserves V e h))
    forward V (P.etaS f) h = Laws.function-eta V h
    forward V (P.pairEtaS p) h = Laws.pair-eta V h
    forward V (P.lamS e) (G.conv c F h) = carry-conv {e = L.eq-lam (P.equation e)} c F
      {h = h} {k = R.preserves V (P.lamS e) h} (forward V (P.lamS e) h)
    forward V (P.appS e d) (G.conv c F h) = carry-conv {e = L.eq-app (P.equation e) (P.equation d)} c F
      {h = h} {k = R.preserves V (P.appS e d) h} (forward V (P.appS e d) h)
    forward V (P.pairS e d) (G.conv c F h) = carry-conv {e = L.eq-pair (P.equation e) (P.equation d)} c F
      {h = h} {k = R.preserves V (P.pairS e d) h} (forward V (P.pairS e d) h)
    forward V (P.firstS e) (G.conv c F h) = carry-conv {e = L.eq-first (P.equation e)} c F
      {h = h} {k = R.preserves V (P.firstS e) h} (forward V (P.firstS e) h)
    forward V (P.secondS e) (G.conv c F h) = carry-conv {e = L.eq-second (P.equation e)} c F
      {h = h} {k = R.preserves V (P.secondS e) h} (forward V (P.secondS e) h)
    forward V (P.betaS body x) (G.conv c F h) = carry-conv {e = L.eq-beta body x} c F
      {h = h} {k = R.preserves V (P.betaS body x) h} (forward V (P.betaS body x) h)
    forward V (P.fstBetaS x y) (G.conv c F h) = carry-conv {e = L.eq-beta-first x y} c F
      {h = h} {k = R.preserves V (P.fstBetaS x y) h} (forward V (P.fstBetaS x y) h)
    forward V (P.sndBetaS x y) (G.conv c F h) = carry-conv {e = L.eq-beta-second x y} c F
      {h = h} {k = R.preserves V (P.sndBetaS x y) h} (forward V (P.sndBetaS x y) h)
    forward V (P.lamS e) (G.lam F h) = carry-lam {e = P.equation e} F
      {h = h} {k = R.preserves (G.snocV V F) e h} (forward (G.snocV V F) e h)
    forward V (P.appS e d) h@(G.app F f x) = carry-app {e = P.equation e} {P.equation d}
      F (S.formation V h) {f} {R.preserves V e f} {x} {R.preserves V d x}
      (forward V e f) (forward V d x)
    forward V (P.pairS e d) (G.pair F x y) = carry-pair {e = P.equation e} {P.equation d}
      F (S.singleForm (R.preserves V e x) F) {x} {R.preserves V e x} {y} {R.preserves V d y}
      (forward V e x) (forward V d y)
    forward V (P.firstS e) (G.first F h) = carry-first {e = P.equation e} F
      {h = h} {k = R.preserves V e h} (forward V e h)
    forward V (P.secondS e) h@(G.second F G p) = carry-second {e = P.equation e}
      F G (S.formation V h) {p} {R.preserves V e p} (forward V e p)
    forward V (P.betaS body x) (G.app F h k) = Laws.beta V F h k
    forward V (P.fstBetaS x y) (G.first F h) = Laws.first-beta V F h
    forward V (P.sndBetaS x y) (G.second F G h) = Laws.second-beta V F G h

    -- The normalizer for the semantic interface uses an independently
    -- derived path to normal form. Coherence of the authored equations
    -- identifies it with the directed reduction followed above, even if
    -- the clock, ticket and warrant spaces have nontrivial paths.
    normalized-warrant : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t} (V : G.Valid s)
      (h : G.Has s A t) →
      fst (B.authored V (R.readback V h)) ≡
      snd (Interface.normalize (B.worlds s) (B.family (B.worlds s) A) (t , fst (B.authored V h)))
    normalized-warrant {s = s} {A} {t} V h = funExt λ γ →
      W.read-term normal ν γ ∙ sym (fromPathP (canonical γ))
        ∙ cong (subst (B.El A (ρ γ)) (D.normalization t (ρ γ))) (sym (W.read-term h ν γ))
      where
      ν = B.variables V
      ρ = B.I.env (B.worlds s)
      normal = R.readback V h
      canonical : (γ : B.I.World (B.worlds s)) →
        PathP (λ i → B.El A (ρ γ) (D.normalization t (ρ γ) i))
          (W.evalW h (ρ γ) (W.read-vars ν γ)) (W.evalW normal (ρ γ) (W.read-vars ν γ))
      canonical γ = subst
        (λ p → PathP (λ i → B.El A (ρ γ) (p i))
          (W.evalW h (ρ γ) (W.read-vars ν γ)) (W.evalW normal (ρ γ) (W.read-vars ν γ)))
        (all-derivations (P.equation (P.normalize t)) (N.normalizes t) (ρ γ))
        (forward V (P.normalize t) h (ρ γ) (W.read-vars ν γ))

    -- The returning resident is accepted at the exact transported evidence
    -- installed by the old interface, including its warrant and continuation.
    authored-normal : ∀ {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t} (V : G.Valid s)
      (h : G.Has s A t) → let Ω = B.worlds s ; F = B.family Ω A in
      B.Old.Expr Ω F (Interface.emit Ω F (Interface.normalize Ω F (t , fst (B.authored V h))))
    authored-normal {s = s} {A} {t} V h = subst
      (λ w → B.Old.Expr (B.worlds s) (B.family (B.worlds s) A) (L.embed (L.nf t) , w))
      (normalized-warrant V h) (snd (B.authored V (R.readback V h)))
