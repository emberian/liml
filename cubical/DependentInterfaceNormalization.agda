{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceNormalization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (PathPIsoPath; compPathlEquiv; compPathrEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isSet→SquareP)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; ΣPath≃PathΣ; Σ-contractFst)
import DependentInterface
import PureLambdaNormal as L
import PureLambdaDenotation
import PureLambdaCanonical as C
import PureLambdaSoundness as S
import PureLambdaStability as T
import PureLambdaCompare as F
import PureLambdaEquations as E
import PureLambdaStructure as St

module Model {ℓ} (Key Ticket : Type ℓ) where
  module I = DependentInterface.Model Key Ticket
  module D = PureLambdaDenotation.Model Key Ticket

  module At {Γ : L.Ctx} {a : L.Ty} (Ω : I.Context Γ) (A : I.Family Ω a) where
    Raw = I.Typed {Ω = Ω} A
    Proof = I.Evidence {Ω = Ω} A

    Normal : Type ℓ
    Normal = Σ[ n ∈ L.Nf Γ a ] Proof (L.embed n)

    normalize : Raw → Normal
    normalize (t , w) = L.nf t , λ γ →
      subst (A γ) (D.normalization t (I.env Ω γ)) (w γ)

    emit : Normal → Raw
    emit (n , h) = L.embed n , h

    -- The ordinary presented syntax is a set quotient. Its displayed
    -- fiber here contains the full evidence type at its canonical term.
    Presented : Type ℓ
    Presented = Σ[ z ∈ C.Presented Γ a ] Proof (L.embed (C.canonical z))

    classification : Presented ≃ Normal
    classification = Σ-cong-equiv-fst {B = λ n → Proof (L.embed n)} C.canonical-equivalence

    observe : Raw → (γ : I.World Ω) → Σ (D.Val a) (A γ)
    observe (t , w) γ = D.eval t (I.env Ω γ) , w γ

    observes : (x : Raw) → observe x ≡ observe (emit (normalize x))
    observes (t , h) i γ = D.normalization t (I.env Ω γ) i ,
                            subst-filler (A γ) (D.normalization t (I.env Ω γ)) (h γ) i

    -- A path includes a change of normal code and a dependent path of
    -- proofs over it. No truncation is applied to either proof fiber.
    normal-path : (x y : Normal) →
      (Σ[ p ∈ fst x ≡ fst y ] PathP (λ i → Proof (L.embed (p i))) (snd x) (snd y))
      ≃ (x ≡ y)
    normal-path x y = ΣPath≃PathΣ

    -- At a fixed authored body, normalization is an equivalence on
    -- witnesses and on all their paths. Even the semantic carrier may
    -- have higher paths in this statement.
    witness-equivalence : (t : L.Term Γ a) → Proof t ≃ Proof (L.embed (L.nf t))
    witness-equivalence t = equivΠCod λ γ → pathToEquiv (cong (A γ) (D.normalization t (I.env Ω γ)))

    same-source-path : (t : L.Term Γ a) (h k : Proof t) →
      (h ≡ k) ≃ (normalize (t , h) ≡ normalize (t , k))
    same-source-path t h k =
      congEquiv {x = h} {y = k} (witness-equivalence t)
      ∙ₑ invEquiv (Σ-contractFst {B = line} (refl , F.nfSet _ _ refl))
      ∙ₑ normal-path (normalize (t , h)) (normalize (t , k))
      where
      line : L.nf t ≡ L.nf t → Type ℓ
      line p = PathP (λ i → Proof (L.embed (p i))) (snd (normalize (t , h))) (snd (normalize (t , k)))

    Route : Raw → Raw → Type ℓ
    Route x y = (γ : I.World Ω) → fst (observe x γ) ≡ fst (observe y γ)

    Along : (x y : Raw) → Route x y → Type ℓ
    Along x y r = PathP (λ i → (γ : I.World Ω) → A γ (r γ i)) (snd x) (snd y)

    Over : (x y : Raw) → fst x L.≈ fst y → Type ℓ
    Over x y e = Along x y (λ γ → D.sound e (I.env Ω γ))

    Compatible : Raw → Raw → Type ℓ
    Compatible x y = Σ[ e ∈ fst x L.≈ fst y ] Over x y e

    -- Around the square, a source value moves to its value after
    -- normalization at each end; the normal-form path closes the top.
    RouteSquare : (x y : Raw) → fst x L.≈ fst y → Route x y → Type ℓ
    RouteSquare x y e r = (γ : I.World Ω) →
      Square (r γ) (cong (λ n → D.eval (L.embed n) (I.env Ω γ)) (E.nf-invariant e))
             (D.normalization (fst x) (I.env Ω γ)) (D.normalization (fst y) (I.env Ω γ))

    private
      classify-route : (x y : Raw) (e : fst x L.≈ fst y) (r : Route x y) →
        RouteSquare x y e r → Along x y r ≃ (normalize x ≡ normalize y)
      classify-route x y e r square = pathToEquiv along
        ∙ₑ invEquiv (Σ-contractFst {B = fiber-line} (p , F.nfSet _ _ p))
        ∙ₑ normal-path (normalize x) (normalize y)
        where
        p = E.nf-invariant e
        fiber-line : L.nf (fst x) ≡ L.nf (fst y) → Type ℓ
        fiber-line v = PathP (λ i → Proof (L.embed (v i))) (snd (normalize x)) (snd (normalize y))
        along : Along x y r ≡ fiber-line p
        along i = PathP (λ j → (γ : I.World Ω) → A γ (square γ i j))
          (λ γ → snd (observes x i γ)) (λ γ → snd (observes y i γ))

    canonical-route : (x y : Raw) → fst x L.≈ fst y → Route x y
    canonical-route x y e γ =
      D.normalization (fst x) (I.env Ω γ)
      ∙∙ cong (λ n → D.eval (L.embed n) (I.env Ω γ)) (E.nf-invariant e)
      ∙∙ sym (D.normalization (fst y) (I.env Ω γ))

    canonical-square : (x y : Raw) (e : fst x L.≈ fst y) →
      RouteSquare x y e (canonical-route x y e)
    canonical-square x y e γ i = doubleCompPath-filler
      (D.normalization (fst x) (I.env Ω γ))
      (cong (λ n → D.eval (L.embed n) (I.env Ω γ)) (E.nf-invariant e))
      (sym (D.normalization (fst y) (I.env Ω γ))) (~ i)

    OverCanonical : (x y : Raw) → fst x L.≈ fst y → Type ℓ
    OverCanonical x y e = Along x y (canonical-route x y e)

    canonical-over : (x y : Raw) (e : fst x L.≈ fst y) →
      OverCanonical x y e ≃ (normalize x ≡ normalize y)
    canonical-over x y e = classify-route x y e (canonical-route x y e) (canonical-square x y e)

    ConversionSquare : (x y : Raw) → fst x L.≈ fst y → Type ℓ
    ConversionSquare x y e = RouteSquare x y e (λ γ → D.sound e (I.env Ω γ))

    coherent-over : (x y : Raw) (e : fst x L.≈ fst y) →
      ConversionSquare x y e → Over x y e ≃ (normalize x ≡ normalize y)
    coherent-over x y e = classify-route x y e (λ γ → D.sound e (I.env Ω γ))

    -- Traverse the given conversion, then undo the canonical route. The
    -- loop acts on the *source witness*. Once canonical compatibility is
    -- fixed, the fixed-point paths classify ordinary compatibility exactly.
    Fixed : (x y : Raw) → fst x L.≈ fst y → Type ℓ
    Fixed x y e = (γ : I.World Ω) →
      subst (A γ) (D.sound e (I.env Ω γ) ∙ sym (canonical-route x y e γ)) (snd x γ) ≡ snd x γ

    ordinary-fixed : (x y : Raw) (e : fst x L.≈ fst y) →
      OverCanonical x y e → Over x y e ≃ Fixed x y e
    ordinary-fixed x y e c = isoToEquiv
      (iso (λ h γ i → h i γ) (λ f i γ → f γ i) (λ _ → refl) (λ _ → refl))
      ∙ₑ equivΠCod pointwise
      where
      pointwise : (γ : I.World Ω) →
        let p = D.sound e (I.env Ω γ)
            q = canonical-route x y e γ
            h = snd x γ
            k = snd y γ
        in PathP (λ i → A γ (p i)) h k ≃ (subst (A γ) (p ∙ sym q) h ≡ h)
      pointwise γ =
        isoToEquiv (PathPIsoPath (λ i → A γ (p i)) h k)
        ∙ₑ congEquiv (pathToEquiv (cong (A γ) (sym q)))
        ∙ₑ compPathrEquiv (fromPathP (λ i → c (~ i) γ))
        ∙ₑ compPathlEquiv (substComposite (A γ) p (sym q) h)
        where
        p = D.sound e (I.env Ω γ)
        q = canonical-route x y e γ
        h = snd x γ
        k = snd y γ

    at-normalized-equality : (x y : Raw) (e : fst x L.≈ fst y) →
      normalize x ≡ normalize y → Over x y e ≃ Fixed x y e
    at-normalized-equality x y e eq = ordinary-fixed x y e (fst (invEquiv (canonical-over x y e)) eq)

    Tracks : {x y : Normal} → (fst x ≡ fst y) →
             (observe (emit x) ≡ observe (emit y)) → Type ℓ
    Tracks p q = (γ : I.World Ω) → cong fst (λ i → q i γ) ≡
                                cong (λ n → D.eval (L.embed n) (I.env Ω γ)) p

    assemble-along : {x y : Normal} (p : fst x ≡ fst y)
      (q : observe (emit x) ≡ observe (emit y)) → Tracks {x} {y} p q → x ≡ y
    assemble-along {x} {y} p q tracks i = p i , λ γ →
      subst (λ s → PathP (λ j → A γ (s j)) (snd x γ) (snd y γ))
        (tracks γ) (λ j → snd (q j γ)) i

    -- This hypothesis bounds equality of the underlying interface values.
    -- It places no bound on the evidence types A γ v.
    module WithSetValues (set : isSet (D.Val a)) where
      assemble : {x y : Normal} (p : fst x ≡ fst y) →
        observe (emit x) ≡ observe (emit y) → x ≡ y
      assemble p q = assemble-along p q (λ γ → set _ _ _ _)

      stable : (x : Normal) → normalize (emit x) ≡ x
      stable x = assemble (T.normal-stable (fst x)) (sym (observes (emit x)))

      -- For a *chosen* source conversion, classify the entire space of
      -- compatible proof paths, including all its higher identifications.
      over-equivalence : (x y : Raw) (e : fst x L.≈ fst y) →
        Over x y e ≃ (normalize x ≡ normalize y)
      over-equivalence x y e = coherent-over x y e (λ γ → isSet→SquareP (λ _ _ → set) _ _ _ _)

      preserves : {x y : Raw} → Compatible x y → normalize x ≡ normalize y
      preserves {x} {y} (e , h) = fst (over-equivalence x y e) h

      reflects : {x y : Raw} → normalize x ≡ normalize y → Compatible x y
      reflects {x} {y} p = e , fst (invEquiv (over-equivalence x y e)) p
        where e = S.readback-complete (fst x) (fst y) (cong fst p)

  module Substitution {Γ Δ a} {Ω : I.Context Γ} {Θ : I.Context Δ} (θ : I.Map Ω Θ)
                      (A : I.Family Ω a) where
    module O = At Ω A
    module B = At Θ (I.pull θ A)

    normal-substitute : O.Normal → B.Normal
    normal-substitute n = B.normalize (I.substitute {A = A} θ (O.emit n))

    -- Pulling a witnessed term reads its original value AND witness at
    -- the mapped world. This comparison uses the actual tracking path.
    observe-substitute : (x : O.Raw) →
      (λ δ → O.observe x (I.on θ δ)) ≡ B.observe (I.substitute {A = A} θ x)
    observe-substitute (t , h) i δ = I.value-sub θ t δ (~ i) ,
      subst-filler (A (I.on θ δ)) (sym (I.value-sub θ t δ)) (h (I.on θ δ)) i

    private
      outcome : O.Raw → B.Normal
      outcome x = B.normalize (I.substitute {A = A} θ x)

      code : (x : O.Raw) → fst (normal-substitute (O.normalize x)) ≡ fst (outcome x)
      code x = E.nf-invariant (St.subst-eq (I.syntax-map θ) (L.eq-sym (S.normalizes (fst x))))

      views : (x : O.Raw) → B.observe (B.emit (normal-substitute (O.normalize x))) ≡
                             B.observe (B.emit (outcome x))
      views x =
        sym (B.observes (I.substitute {A = A} θ (O.emit (O.normalize x))))
        ∙ sym (observe-substitute (O.emit (O.normalize x)))
        ∙ (λ i δ → O.observes x (~ i) (I.on θ δ))
        ∙ observe-substitute x ∙ B.observes (I.substitute {A = A} θ x)

    SubstitutionSquare : O.Raw → Type ℓ
    SubstitutionSquare x = B.Tracks {normal-substitute (O.normalize x)} {outcome x} (code x) (views x)

    substitute-along : (x : O.Raw) → SubstitutionSquare x →
      normal-substitute (O.normalize x) ≡ B.normalize (I.substitute {A = A} θ x)
    substitute-along x = B.assemble-along (code x) (views x)

    module WithSetValues (set : isSet (D.Val a)) where
      substitute-square : (x : O.Raw) →
        normal-substitute (O.normalize x) ≡ B.normalize (I.substitute {A = A} θ x)
      substitute-square x = substitute-along x (λ δ → set _ _ _ _)

  -- The normal action is unital and compositional on witnessed packages.
  -- A first substitution may create a redex and its readback changes the
  -- actual proof handed to the next substitution.
  module Units {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) (set : isSet (D.Val a)) where
    module U = Substitution (I.identity {Ω = Ω}) A
    module V = U.O.WithSetValues set

    normal-id : (n : U.O.Normal) → U.normal-substitute n ≡ n
    normal-id n = V.assemble
      (cong L.nf (St.subst-id (L.embed (fst n))) ∙ T.normal-stable (fst n))
      (sym (U.B.observes (I.substitute {A = A} I.identity (U.O.emit n)))
       ∙ sym (U.observe-substitute (U.O.emit n)))

  module Composition {Γ Δ Ξ a} {Ω : I.Context Γ} {Θ : I.Context Δ} {Φ : I.Context Ξ}
    (θ : I.Map Ω Θ) (τ : I.Map Θ Φ) (A : I.Family Ω a) (set : isSet (D.Val a)) where
    module L₁ = Substitution θ A
    module L₂ = Substitution τ (I.pull θ A)
    module L₃ = Substitution (I.compose θ τ) A
    module V = L₃.B.WithSetValues set

    normal-compose : (n : L₁.O.Normal) →
      L₂.normal-substitute (L₁.normal-substitute n) ≡ L₃.normal-substitute n
    normal-compose n = V.assemble
      (E.nf-invariant (St.subst-eq (I.syntax-map τ) (L.eq-sym (S.normalizes (fst once))))
       ∙ cong L.nf (St.subst-comp (I.syntax-map θ) (I.syntax-map τ) (fst raw)))
      (sym (L₂.B.observes (I.substitute {A = I.pull θ A} τ intermediate))
       ∙ sym (L₂.observe-substitute intermediate)
       ∙ (λ i δ → L₁.B.observes once (~ i) (I.on τ δ))
       ∙ (λ i δ → L₁.observe-substitute raw (~ i) (I.on τ δ))
       ∙ L₃.observe-substitute raw ∙ L₃.B.observes (I.substitute {A = A} (I.compose θ τ) raw))
      where
      raw = L₁.O.emit n
      once = I.substitute {A = A} θ raw
      intermediate = L₁.B.emit (L₁.normal-substitute n)
