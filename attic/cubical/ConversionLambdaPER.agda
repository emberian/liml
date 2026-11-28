{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaPER where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaNfRenaming

module For {ℓ} (Base : Type ℓ) (Constant : ConversionLambda.Over.Sort Base → Type ℓ) where
  open ConversionLambdaNormal.For Base Constant
  open ConversionLambdaNfRenaming.For Base Constant using (neId; neComp)

  -- Neutral functions extend along renamings. An arbitrary host function of
  -- type Val Γ (A ⇒ B) need not respect this action. Good records precisely
  -- the three properties used to interpret a lambda at a future context.
  mutual
    Rel : (A : Sort) {Γ : Ctx} → Val Γ A → Val Γ A → Type ℓ
    Rel (ground _) v w = v ≡ w
    Rel (A ⇒ B) {Γ} f h = ∀ {Δ} (r : Ren Γ Δ) (a : Val Δ A) →
      Good A a → Rel B (f r a) (h r a)

    Good : (A : Sort) {Γ : Ctx} → Val Γ A → Type ℓ
    Good (ground _) v = Unit*
    Good (A ⇒ B) {Γ} f =
      (∀ {Δ} (r : Ren Γ Δ) (a : Val Δ A) → Good A a → Good B (f r a)) ×
      (∀ {Δ} (r : Ren Γ Δ) (a b : Val Δ A) →
        Good A a → Good A b → Rel A a b → Rel B (f r a) (f r b)) ×
      (∀ {Δ Θ} (r : Ren Γ Δ) (s : Ren Δ Θ) (a : Val Δ A) → Good A a →
        Rel B (renV {A = B} s (f r a)) (f (thenR r s) (renV {A = A} s a)))

  goodFun : ∀ {Γ A B} {f : Val Γ (A ⇒ B)} →
    (∀ {Δ} (r : Ren Γ Δ) (a : Val Δ A) → Good A a → Good B (f r a)) →
    (∀ {Δ} (r : Ren Γ Δ) (a b : Val Δ A) →
      Good A a → Good A b → Rel A a b → Rel B (f r a) (f r b)) →
    (∀ {Δ Θ} (r : Ren Γ Δ) (s : Ren Δ Θ) (a : Val Δ A) → Good A a →
      Rel B (renV {A = B} s (f r a)) (f (thenR r s) (renV {A = A} s a))) →
    Good (A ⇒ B) f
  goodFun g c n = g , c , n

  goodApp : ∀ {Γ A B} {f : Val Γ (A ⇒ B)} → Good (A ⇒ B) f →
    ∀ {Δ} (r : Ren Γ Δ) (a : Val Δ A) → Good A a → Good B (f r a)
  goodApp g = fst g

  appCong : ∀ {Γ A B} {f : Val Γ (A ⇒ B)} → Good (A ⇒ B) f →
    ∀ {Δ} (r : Ren Γ Δ) (a b : Val Δ A) →
    Good A a → Good A b → Rel A a b → Rel B (f r a) (f r b)
  appCong g = fst (snd g)

  appNat : ∀ {Γ A B} {f : Val Γ (A ⇒ B)} → Good (A ⇒ B) f →
    ∀ {Δ Θ} (r : Ren Γ Δ) (s : Ren Δ Θ) (a : Val Δ A) → Good A a →
    Rel B (renV {A = B} s (f r a)) (f (thenR r s) (renV {A = A} s a))
  appNat g = snd (snd g)

  relRefl : (A : Sort) {Γ : Ctx} (v : Val Γ A) → Rel A v v
  relRefl (ground _) v = refl
  relRefl (A ⇒ B) f r a ga = relRefl B (f r a)

  relSym : (A : Sort) {Γ : Ctx} (v w : Val Γ A) → Rel A v w → Rel A w v
  relSym (ground _) v w p = sym p
  relSym (A ⇒ B) f h p r a ga = relSym B (f r a) (h r a) (p r a ga)

  relTrans : (A : Sort) {Γ : Ctx} (u v w : Val Γ A) → Rel A u v → Rel A v w → Rel A u w
  relTrans (ground _) u v w p q = p ∙ q
  relTrans (A ⇒ B) e f h p q r a ga = relTrans B (e r a) (f r a) (h r a) (p r a ga) (q r a ga)

  pathRel : (A : Sort) {Γ : Ctx} (v w : Val Γ A) → v ≡ w → Rel A v w
  pathRel A v w p = subst (Rel A v) p (relRefl A v)

  renRel : (A : Sort) {Γ Δ : Ctx} (r : Ren Γ Δ) (v w : Val Γ A) → Rel A v w →
    Rel A (renV {A = A} r v) (renV {A = A} r w)
  renRel (ground _) r v w p = cong (renNe r) p
  renRel (A ⇒ B) r f h p s a ga = p (thenR r s) a ga

  renGood : (A : Sort) {Γ Δ : Ctx} (r : Ren Γ Δ) (v : Val Γ A) → Good A v →
    Good A (renV {A = A} r v)
  renGood (ground _) r v g = tt*
  renGood (A ⇒ B) r f (g , c , n) =
    (λ s → g (thenR r s)) , (λ s → c (thenR r s)) , λ s → n (thenR r s)

  renId : (A : Sort) {Γ : Ctx} (v : Val Γ A) → renV {A = A} idR v ≡ v
  renId (ground _) v = neId v
  renId (A ⇒ B) f = refl

  renComp : (A : Sort) {Γ Δ Θ : Ctx} (r : Ren Γ Δ) (s : Ren Δ Θ) (v : Val Γ A) →
    renV {A = A} s (renV {A = A} r v) ≡ renV {A = A} (thenR r s) v
  renComp (ground _) r s v = neComp r s v
  renComp (A ⇒ B) r s v = refl

  -- Reflection commutes with semantic weakening even on arbitrary host
  -- arguments, because the argument enters only as its quoted normal form.
  reflectRen : (A : Sort) {Γ Δ : Ctx} (r : Ren Γ Δ) (n : Ne Γ A) →
    renV {A = A} r (reflect {A = A} n) ≡ reflect {A = A} (renNe r n)
  reflectRen (ground _) r n = refl
  reflectRen (A ⇒ B) r n i s a =
    reflect {A = B} (neComp r s n (~ i) · quoteV {A = A} a)

  mutual
    reflectGood : (A : Sort) {Γ : Ctx} (n : Ne Γ A) → Good A (reflect {A = A} n)
    reflectGood (ground _) n = tt*
    reflectGood (A ⇒ B) n =
      (λ r a ga → reflectGood B (renNe r n · quoteV {A = A} a)) ,
      (λ r a b ga gb e → pathRel B _ _
        (cong (λ q → reflect {A = B} (renNe r n · q)) (quoteRel A a b ga gb e))) ,
      λ r s a ga → pathRel B _ _
        (reflectRen B s (renNe r n · quoteV {A = A} a) ∙
         cong (reflect {A = B})
           (cong₂ _·_ (neComp r s n) (quoteNat A s a ga)))

    quoteRel : (A : Sort) {Γ : Ctx} (v w : Val Γ A) → Good A v → Good A w →
      Rel A v w → quoteV {A = A} v ≡ quoteV {A = A} w
    quoteRel (ground _) v w gv gw e = cong atom e
    quoteRel (A ⇒ B) f h gf gh e = cong abs
      (quoteRel B _ _ (fst gf wk _ (reflectGood A (head top)))
        (fst gh wk _ (reflectGood A (head top))) (e wk _ (reflectGood A (head top))))

    quoteNat : (A : Sort) {Γ Δ : Ctx} (r : Ren Γ Δ) (v : Val Γ A) → Good A v →
      renNf r (quoteV {A = A} v) ≡ quoteV {A = A} (renV {A = A} r v)
    quoteNat (ground _) r v gv = refl
    quoteNat (A ⇒ B) {Γ} {Δ} r f (g , c , n) = cong abs
      (quoteNat B (liftR r) (f wk z) (g wk z gz) ∙
       quoteRel B _ _
         (renGood B (liftR r) (f wk z) (g wk z gz))
         (g (thenR r wk) _ (reflectGood A (head top)))
         (relTrans B _ _ _
           (n wk (liftR r) z gz)
           (pathRel B _ _ (cong (f (thenR r wk)) (reflectRen A (liftR r) (head top))))))
      where
      z : Val (Γ ▻ A) A
      z = reflect {A = A} (head top)
      gz : Good A z
      gz = reflectGood A (head top)

  quote-reflexive : (A : Sort) {Γ : Ctx} (v : Val Γ A) (g : Good A v) →
    quoteRel A v v g g (relRefl A v) ≡ refl
  quote-reflexive (ground _) v g = refl
  quote-reflexive (A ⇒ B) f g i = cong abs
    (quote-reflexive B (f wk (reflect {A = A} (head top))) (fst g wk _ (reflectGood A (head top))) i)
