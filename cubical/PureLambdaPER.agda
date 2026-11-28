{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaPER where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import PureLambdaNormal
open import PureLambdaNfRenaming using (neId; neComp)

-- Neutral functions extend along renamings. An arbitrary host function of
-- type Val Γ (A ⇒ B) need not respect this action. Good records precisely
-- the three properties used to interpret a lambda at a future context.
mutual
  Rel : (A : Ty) {Γ : Ctx} → Val Γ A → Val Γ A → Type
  Rel key v w = v ≡ w
  Rel ticket v w = v ≡ w
  Rel (A ⊗ B) v w = Rel A (fst v) (fst w) × Rel B (snd v) (snd w)
  Rel (A ⇒ B) {Γ} f h = ∀ {Δ} (r : Ren Γ Δ) (a : Val Δ A) →
    Good A a → Rel B (f r a) (h r a)

  Good : (A : Ty) {Γ : Ctx} → Val Γ A → Type
  Good key v = Unit
  Good ticket v = Unit
  Good (A ⊗ B) v = Good A (fst v) × Good B (snd v)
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

relRefl : (A : Ty) {Γ : Ctx} (v : Val Γ A) → Rel A v v
relRefl key v = refl
relRefl ticket v = refl
relRefl (A ⊗ B) (a , b) = relRefl A a , relRefl B b
relRefl (A ⇒ B) f r a ga = relRefl B (f r a)

relSym : (A : Ty) {Γ : Ctx} (v w : Val Γ A) → Rel A v w → Rel A w v
relSym key v w p = sym p
relSym ticket v w p = sym p
relSym (A ⊗ B) (a , b) (a′ , b′) (p , q) = relSym A a a′ p , relSym B b b′ q
relSym (A ⇒ B) f h p r a ga = relSym B (f r a) (h r a) (p r a ga)

relTrans : (A : Ty) {Γ : Ctx} (u v w : Val Γ A) → Rel A u v → Rel A v w → Rel A u w
relTrans key u v w p q = p ∙ q
relTrans ticket u v w p q = p ∙ q
relTrans (A ⊗ B) (a , b) (a′ , b′) (a″ , b″) (p , q) (p′ , q′) =
  relTrans A a a′ a″ p p′ , relTrans B b b′ b″ q q′
relTrans (A ⇒ B) e f h p q r a ga = relTrans B (e r a) (f r a) (h r a) (p r a ga) (q r a ga)

pathRel : (A : Ty) {Γ : Ctx} (v w : Val Γ A) → v ≡ w → Rel A v w
pathRel A v w p = subst (Rel A v) p (relRefl A v)

renRel : (A : Ty) {Γ Δ : Ctx} (r : Ren Γ Δ) (v w : Val Γ A) → Rel A v w →
  Rel A (renV {A = A} r v) (renV {A = A} r w)
renRel key r v w p = cong (renNe r) p
renRel ticket r v w p = cong (renNe r) p
renRel (A ⊗ B) r (a , b) (a′ , b′) (p , q) = renRel A r a a′ p , renRel B r b b′ q
renRel (A ⇒ B) r f h p s a ga = p (thenR r s) a ga

renGood : (A : Ty) {Γ Δ : Ctx} (r : Ren Γ Δ) (v : Val Γ A) → Good A v →
  Good A (renV {A = A} r v)
renGood key r v g = tt
renGood ticket r v g = tt
renGood (A ⊗ B) r (a , b) (ga , gb) = renGood A r a ga , renGood B r b gb
renGood (A ⇒ B) r f (g , c , n) =
  (λ s → g (thenR r s)) , (λ s → c (thenR r s)) , λ s → n (thenR r s)

renId : (A : Ty) {Γ : Ctx} (v : Val Γ A) → renV {A = A} idR v ≡ v
renId key v = neId v
renId ticket v = neId v
renId (A ⊗ B) (a , b) i = renId A a i , renId B b i
renId (A ⇒ B) f = refl

renComp : (A : Ty) {Γ Δ Θ : Ctx} (r : Ren Γ Δ) (s : Ren Δ Θ) (v : Val Γ A) →
  renV {A = A} s (renV {A = A} r v) ≡ renV {A = A} (thenR r s) v
renComp key r s v = neComp r s v
renComp ticket r s v = neComp r s v
renComp (A ⊗ B) r s (a , b) i = renComp A r s a i , renComp B r s b i
renComp (A ⇒ B) r s v = refl

-- Reflection commutes with semantic weakening even on arbitrary host
-- arguments, because the argument enters only as its quoted normal form.
reflectRen : (A : Ty) {Γ Δ : Ctx} (r : Ren Γ Δ) (n : Ne Γ A) →
  renV {A = A} r (reflect {A = A} n) ≡ reflect {A = A} (renNe r n)
reflectRen key r n = refl
reflectRen ticket r n = refl
reflectRen (A ⊗ B) r n i = reflectRen A r (firstN n) i , reflectRen B r (secondN n) i
reflectRen (A ⇒ B) r n i s a =
  reflect {A = B} (neComp r s n (~ i) · quoteV {A = A} a)

mutual
  reflectGood : (A : Ty) {Γ : Ctx} (n : Ne Γ A) → Good A (reflect {A = A} n)
  reflectGood key n = tt
  reflectGood ticket n = tt
  reflectGood (A ⊗ B) n = reflectGood A (firstN n) , reflectGood B (secondN n)
  reflectGood (A ⇒ B) n =
    (λ r a ga → reflectGood B (renNe r n · quoteV {A = A} a)) ,
    (λ r a b ga gb e → pathRel B _ _
      (cong (λ q → reflect {A = B} (renNe r n · q)) (quoteRel A a b ga gb e))) ,
    λ r s a ga → pathRel B _ _
      (reflectRen B s (renNe r n · quoteV {A = A} a) ∙
       cong (reflect {A = B})
         (cong₂ _·_ (neComp r s n) (quoteNat A s a ga)))

  quoteRel : (A : Ty) {Γ : Ctx} (v w : Val Γ A) → Good A v → Good A w →
    Rel A v w → quoteV {A = A} v ≡ quoteV {A = A} w
  quoteRel key v w gv gw e = cong atomK e
  quoteRel ticket v w gv gw e = cong atomT e
  quoteRel (A ⊗ B) (a , b) (a′ , b′) (ga , gb) (ga′ , gb′) (p , q) =
    cong₂ pairN (quoteRel A a a′ ga ga′ p) (quoteRel B b b′ gb gb′ q)
  quoteRel (A ⇒ B) f h gf gh e = cong abs
    (quoteRel B _ _ (fst gf wk _ (reflectGood A (head vz)))
      (fst gh wk _ (reflectGood A (head vz))) (e wk _ (reflectGood A (head vz))))

  quoteNat : (A : Ty) {Γ Δ : Ctx} (r : Ren Γ Δ) (v : Val Γ A) → Good A v →
    renNf r (quoteV {A = A} v) ≡ quoteV {A = A} (renV {A = A} r v)
  quoteNat key r v gv = refl
  quoteNat ticket r v gv = refl
  quoteNat (A ⊗ B) r (a , b) (ga , gb) = cong₂ pairN (quoteNat A r a ga) (quoteNat B r b gb)
  quoteNat (A ⇒ B) {Γ} {Δ} r f (g , c , n) = cong abs
    (quoteNat B (liftR r) (f wk z) (g wk z gz) ∙
     quoteRel B _ _
       (renGood B (liftR r) (f wk z) (g wk z gz))
       (g (thenR r wk) _ (reflectGood A (head vz)))
       (relTrans B _ _ _
         (n wk (liftR r) z gz)
         (pathRel B _ _ (cong (f (thenR r wk)) (reflectRen A (liftR r) (head vz))))))
    where
    z : Val (Γ ▻ A) A
    z = reflect {A = A} (head vz)
    gz : Good A z
    gz = reflectGood A (head vz)
