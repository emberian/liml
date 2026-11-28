{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeArchiveTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Relation.Nullary using (yes; no; decRec)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as Mere
import PureLambdaNormal as L
import PureLambdaEquations as Eq
import PureLambdaCompare as Syntax
import GenerativeTelescope as G
import GenerativeReadback as R
import GenerativeNormalCheck as Check
import GenerativeNormalReceiptLoops

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module M = GenerativeNormalReceiptLoops.Model K T Answers using (module At)
  module At {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a) (receiver : G.Valid s) (formed : G.Form s A) where
    private module View = M.At s A using (Normal; canonical; saved)

    record Origin : Type where
      constructor author
      field
        valid : G.Valid s
        term : L.Term Γ a
        typed : G.Has s A term
    open Origin

    -- Eligibility is merely a property of the normal body. The actual
    -- receiving derivation comes from the normal checker in this cut.
    Codes = Σ[ n ∈ L.Nf Γ a ] Mere.∥ G.Has s A (L.embed n) ∥₁
    labels : isSet Codes
    labels = isSetΣSndProp Syntax.nfSet (λ _ → Mere.squash₁)

    private
      body : Origin → L.Nf Γ a
      body z = L.nf (term z)
      normalized : (z : Origin) → G.Has s A (L.embed (body z))
      normalized z = R.readback (valid z) (typed z)
      check : (l : Codes) → G.Has s A (L.embed (fst l))
      check (n , ok) = decRec (λ h → h) (λ refuse → Empty.rec (Mere.rec Empty.isProp⊥ refuse ok))
        (Check.check receiver formed n)

    label : Origin → Codes
    label z = body z , Mere.∣ normalized z ∣₁
    image : Origin → View.Normal
    image z = View.saved {body z} (valid z) (normalized z)
    reopen : Codes → View.Normal
    reopen l = View.saved {fst l} receiver (check l)

    receipt : (x : Origin) → image x ≡ reopen (label x)
    receipt x i = body x , View.canonical {body x} {body x} refl (valid x) receiver (normalized x) (check (label x)) i

    -- Route along the receiving checker while retaining each origin's
    -- actual correspondence to that checker at the two boundaries.
    Plane : (x y : Origin) → I → Type ℓ
    Plane x y i = receipt x (~ i) ≡ receipt y (~ i)
    Fills : (x y : Origin) (e : label x ≡ label y) → Type ℓ
    Fills x y e = Σ[ path ∈ image x ≡ image y ] PathP (Plane x y) (cong reopen e) path
    fillings : (x y : Origin) (e : label x ≡ label y) → isContr (Fills x y e)
    fillings x y e = isContrSinglP (Plane x y) (cong reopen e)

    move : (x y : Origin) (e : label x ≡ label y) → image x ≡ image y
    move x y e = fst (fst (fillings x y e))
    witness : (x y : Origin) (e : label x ≡ label y) →
      PathP (Plane x y) (cong reopen e) (move x y e)
    witness x y e = snd (fst (fillings x y e))

    identity : (x : Origin) → move x x refl ≡ refl
    identity x = fromPathP {A = Plane x x} (λ i j → receipt x (~ i))

    compose : (x y z : Origin) (e : label x ≡ label y) (d : label y ≡ label z) →
      move x z (e ∙ d) ≡ move x y e ∙ move y z d
    compose x y z e d = fromPathP {A = Plane x z} (cong-∙ reopen e d ◁
      (λ i → witness x y e i ∙ witness y z d i))

    label-edge : (x y : Origin) → term x L.≈ term y → label x ≡ label y
    label-edge x y e = Σ≡Prop {B = λ n → Mere.∥ G.Has s A (L.embed n) ∥₁}
      (λ _ → Mere.squash₁) {u = label x} {v = label y} (Eq.nf-invariant e)
    along : (x y : Origin) → term x L.≈ term y → image x ≡ image y
    along x y e = move x y (label-edge x y e)

    code-of : (x y : Origin) (e : term x L.≈ term y) → cong fst (along x y e) ≡ Eq.nf-invariant e
    code-of x y e = Syntax.nfSet (body x) (body y) (cong fst (along x y e)) (Eq.nf-invariant e)

    coherent : (x y : Origin) (e d : term x L.≈ term y) → along x y e ≡ along x y d
    coherent x y e d = cong (move x y) (labels (label x) (label y) (label-edge x y e) (label-edge x y d))

    unit : (x : Origin) → along x x L.eq-refl ≡ refl
    unit x = cong (move x x) (labels (label x) (label x) (label-edge x x L.eq-refl) refl) ∙ identity x

    fusion : (x y z : Origin) (e : term x L.≈ term y) (d : term y L.≈ term z) →
      along x z (L.eq-trans e d) ≡ along x y e ∙ along y z d
    fusion x y z e d = cong (move x z) (labels (label x) (label z) (label-edge x z (L.eq-trans e d))
      (label-edge x y e ∙ label-edge y z d))
      ∙ compose x y z (label-edge x y e) (label-edge y z d)

    reverse : (x y : Origin) (e : term x L.≈ term y) → along y x (L.eq-sym e) ≡ sym (along x y e)
    reverse x y e = cong (move y x) (labels (label y) (label x) (label-edge y x (L.eq-sym e))
      (sym (label-edge x y e))) ∙ fromPathP {A = Plane y x} (λ i → sym (witness x y (label-edge x y e) i))

