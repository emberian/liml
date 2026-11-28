{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
open import PureLambdaDiscrete using (varIndex)
open import GenerativeAnnotation using (FormCode; ExprCode; nameC; replyC; piC; sigmaC;
  varC; lamC; appC; pairC; firstC; secondC; asC)

-- These first-order trees have no scope or arity indices. The elimination
-- tags carry the arity invisible in their result. A slot is any natural.
mutual
  data RawForm : Type where
    nameW : RawForm
    replyW : RawTerm → RawForm
    piW sigmaW : RawForm → RawForm → RawForm

  data RawTerm : Type where
    slotW : ℕ → RawTerm
    lamW : RawForm → RawTerm → RawTerm
    appW : L.Ty → RawTerm → RawTerm → RawTerm
    pairW : RawForm → RawTerm → RawTerm → RawTerm
    firstW secondW : L.Ty → RawTerm → RawTerm
    asW : RawTerm → RawForm → RawTerm

private variable
  Γ : L.Ctx
  a : L.Ty

mutual
  emitF : FormCode Γ a → RawForm
  emitF nameC = nameW
  emitF (replyC k) = replyW (emitE k)
  emitF (piC A B) = piW (emitF A) (emitF B)
  emitF (sigmaC A B) = sigmaW (emitF A) (emitF B)

  emitE : ExprCode Γ a → RawTerm
  emitE (varC v) = slotW (varIndex v)
  emitE (lamC A t) = lamW (emitF A) (emitE t)
  emitE (appC {a = a} f x) = appW a (emitE f) (emitE x)
  emitE (pairC B x y) = pairW (emitF B) (emitE x) (emitE y)
  emitE (firstC {b = b} p) = firstW b (emitE p)
  emitE (secondC {a = a} p) = secondW a (emitE p)
  emitE (asC t A) = asW (emitE t) (emitF A)

-- Each success comes with a certificate of exact re-encoding. The
-- round-trip below supplies the extra fact that makes failure conclusive.
data Read (A : Type) (P : A → Type) : Type where
  miss : Read A P
  hit : (x : A) → P x → Read A P

Same : {A : Type} {P : A → Type} → Read A P → A → Type
Same miss x = ⊥
Same (hit y _) x = y ≡ x

private
  one : ∀ {A B : Type} {P : A → Type} {Q : B → Type} (f : A → B) →
    (∀ {x} → P x → Q (f x)) → Read A P → Read B Q
  one f g miss = miss
  one f g (hit x p) = hit (f x) (g p)

  two : ∀ {A B C : Type} {P : A → Type} {Q : B → Type} {R : C → Type} (f : A → B → C) →
    (∀ {x y} → P x → Q y → R (f x y)) → Read A P → Read B Q → Read C R
  two f g (hit x p) (hit y q) = hit (f x y) (g p q)
  two f g _ _ = miss

  three : ∀ {A B C D : Type} {P : A → Type} {Q : B → Type} {R : C → Type} {S : D → Type}
    (f : A → B → C → D) → (∀ {x y z} → P x → Q y → R z → S (f x y z)) →
    Read A P → Read B Q → Read C R → Read D S
  three f g (hit x p) (hit y q) (hit z r) = hit (f x y z) (g p q r)
  three f g _ _ _ = miss

  -- Produce a variable directly on a successful comparison. Transport of
  -- an indexed Var along a constant Cubical path need not reduce under
  -- pattern matching; it would leave the closed request checker stuck.
  data Match : L.Ty → L.Ty → Type where
    equal : ∀ {a} → Match a a
    different : ∀ {a b} → Match a b

  combine : (op : L.Ty → L.Ty → L.Ty) → ∀ {a b c d} →
    Match a c → Match b d → Match (op a b) (op c d)
  combine op equal equal = equal
  combine op _ _ = different

  match : (a b : L.Ty) → Match a b
  match L.key L.key = equal
  match L.ticket L.ticket = equal
  match (a L.⇒ b) (c L.⇒ d) = combine L._⇒_ (match a c) (match b d)
  match (a L.⊗ b) (c L.⊗ d) = combine L._⊗_ (match a c) (match b d)
  match _ _ = different

  self : (a : L.Ty) → match a a ≡ equal
  self L.key = refl
  self L.ticket = refl
  self (a L.⇒ b) i = combine L._⇒_ (self a i) (self b i)
  self (a L.⊗ b) i = combine L._⊗_ (self a i) (self b i)

  top : ∀ {Γ a b} → Match b a → Read (L.Var (Γ L.▻ b) a) (λ v → varIndex v ≡ zero)
  top equal = hit L.vz refl
  top different = miss

lookupW : (Γ : L.Ctx) (a : L.Ty) (n : ℕ) → Read (L.Var Γ a) (λ v → varIndex v ≡ n)
lookupW L.∅ _ _ = miss
lookupW (Γ L.▻ b) a zero = top (match b a)
lookupW (Γ L.▻ b) a (suc n) = one L.vs (cong suc) (lookupW Γ a n)

mutual
  readF : (Γ : L.Ctx) (a : L.Ty) (w : RawForm) → Read (FormCode Γ a) (λ t → emitF t ≡ w)
  readF Γ L.key nameW = hit nameC refl
  readF Γ L.ticket (replyW k) = one replyC (cong replyW) (readE Γ L.key k)
  readF Γ (a L.⇒ b) (piW A B) =
    two piC (λ p q → cong₂ piW p q) (readF Γ a A) (readF (Γ L.▻ a) b B)
  readF Γ (a L.⊗ b) (sigmaW A B) =
    two sigmaC (λ p q → cong₂ sigmaW p q) (readF Γ a A) (readF (Γ L.▻ a) b B)
  readF _ _ _ = miss

  readE : (Γ : L.Ctx) (a : L.Ty) (w : RawTerm) → Read (ExprCode Γ a) (λ t → emitE t ≡ w)
  readE Γ a (slotW n) = one varC (cong slotW) (lookupW Γ a n)
  readE Γ (a L.⇒ b) (lamW A t) =
    two lamC (λ p q → cong₂ lamW p q) (readF Γ a A) (readE (Γ L.▻ a) b t)
  readE Γ b (appW a f x) =
    two appC (λ p q → cong₂ (appW a) p q) (readE Γ (a L.⇒ b) f) (readE Γ a x)
  readE Γ (a L.⊗ b) (pairW B x y) =
    three pairC (λ p q r → cong₃ pairW p q r) (readF (Γ L.▻ a) b B) (readE Γ a x) (readE Γ b y)
  readE Γ a (firstW b t) = one firstC (cong (firstW b)) (readE Γ (a L.⊗ b) t)
  readE Γ b (secondW a t) = one secondC (cong (secondW a)) (readE Γ (a L.⊗ b) t)
  readE Γ a (asW t A) = two asC (λ p q → cong₂ asW p q) (readE Γ a t) (readF Γ a A)
  readE _ _ _ = miss

private
  same1 : ∀ {A B : Type} {P : A → Type} {Q : B → Type} (f : A → B)
    (g : ∀ {x} → P x → Q (f x)) (r : Read A P) {x} →
    Same r x → Same (one {Q = Q} f g r) (f x)
  same1 f g miss q = Empty.rec q
  same1 f g (hit _ _) q = cong f q

  same2 : ∀ {A B C : Type} {P : A → Type} {Q : B → Type} {R : C → Type} (f : A → B → C)
    (g : ∀ {x y} → P x → Q y → R (f x y)) (r : Read A P) (s : Read B Q) {x y} →
    Same r x → Same s y → Same (two {R = R} f g r s) (f x y)
  same2 f g miss s p q = Empty.rec p
  same2 f g (hit _ _) miss p q = Empty.rec q
  same2 f g (hit _ _) (hit _ _) p q = cong₂ f p q

  same3 : ∀ {A B C D : Type} {P : A → Type} {Q : B → Type} {R : C → Type} {S : D → Type}
    (f : A → B → C → D) (g : ∀ {x y z} → P x → Q y → R z → S (f x y z))
    (r : Read A P) (s : Read B Q) (t : Read C R) {x y z} →
    Same r x → Same s y → Same t z → Same (three {S = S} f g r s t) (f x y z)
  same3 f g miss s t p q w = Empty.rec p
  same3 f g (hit _ _) miss t p q w = Empty.rec q
  same3 f g (hit _ _) (hit _ _) miss p q w = Empty.rec w
  same3 f g (hit _ _) (hit _ _) (hit _ _) p q w = cong₃ f p q w

lookup-round : (v : L.Var Γ a) → Same (lookupW Γ a (varIndex v)) v
lookup-round (L.vz {Γ} {a}) =
  subst (λ r → Same (top {Γ = Γ} r) (L.vz {Γ} {a})) (sym (self a)) refl
lookup-round (L.vs {Γ} {a} v) =
  same1 {Q = λ u → varIndex u ≡ suc (varIndex v)} L.vs (cong suc) (lookupW Γ a (varIndex v)) (lookup-round v)

mutual
  roundF : (t : FormCode Γ a) → Same (readF Γ a (emitF t)) t
  roundF nameC = refl
  roundF (replyC k) = same1 {Q = λ u → emitF u ≡ emitF (replyC k)} replyC (cong replyW) (readE _ _ (emitE k)) (roundE k)
  roundF (piC A B) = same2 {R = λ u → emitF u ≡ emitF (piC A B)} piC (λ p q → cong₂ piW p q)
    (readF _ _ (emitF A)) (readF _ _ (emitF B)) (roundF A) (roundF B)
  roundF (sigmaC A B) = same2 {R = λ u → emitF u ≡ emitF (sigmaC A B)} sigmaC (λ p q → cong₂ sigmaW p q)
    (readF _ _ (emitF A)) (readF _ _ (emitF B)) (roundF A) (roundF B)

  roundE : (t : ExprCode Γ a) → Same (readE Γ a (emitE t)) t
  roundE (varC v) = same1 {Q = λ u → emitE u ≡ emitE (varC v)} varC (cong slotW) (lookupW _ _ (varIndex v)) (lookup-round v)
  roundE (lamC A t) = same2 {R = λ u → emitE u ≡ emitE (lamC A t)} lamC (λ p q → cong₂ lamW p q)
    (readF _ _ (emitF A)) (readE _ _ (emitE t)) (roundF A) (roundE t)
  roundE (appC {a = a} f x) = same2 {R = λ u → emitE u ≡ emitE (appC f x)} appC (λ p q → cong₂ (appW a) p q)
    (readE _ _ (emitE f)) (readE _ _ (emitE x)) (roundE f) (roundE x)
  roundE (pairC B x y) = same3 {S = λ u → emitE u ≡ emitE (pairC B x y)} pairC (λ p q r → cong₃ pairW p q r)
    (readF _ _ (emitF B)) (readE _ _ (emitE x)) (readE _ _ (emitE y)) (roundF B) (roundE x) (roundE y)
  roundE (firstC {b = b} p) = same1 {Q = λ u → emitE u ≡ emitE (firstC p)} firstC (cong (firstW b)) (readE _ _ (emitE p)) (roundE p)
  roundE (secondC {a = a} p) = same1 {Q = λ u → emitE u ≡ emitE (secondC p)} secondC (cong (secondW a)) (readE _ _ (emitE p)) (roundE p)
  roundE (asC t A) = same2 {R = λ u → emitE u ≡ emitE (asC t A)} asC (λ p q → cong₂ asW p q)
    (readE _ _ (emitE t)) (readF _ _ (emitF A)) (roundE t) (roundF A)

-- The receiver can reject even a putative encoding of a differently
-- scoped tree. Every successful parse is unique at the supplied spine.
module Decoder {A W : Type} (emit : A → W) (read : (w : W) → Read A (λ t → emit t ≡ w))
  (round : (x : A) → Same (read (emit x)) x) where
  find : (w : W) (x : A) → emit x ≡ w → Same (read w) x
  find w x p = subst (λ w → Same (read w) x) p (round x)

  private
    decide-at : (w : W) (r : Read A (λ t → emit t ≡ w)) →
      (∀ x → emit x ≡ w → Same r x) → Dec (Σ A (λ t → emit t ≡ w))
    decide-at w (hit x p) _ = yes (x , p)
    decide-at w miss f = no (λ pair → f (fst pair) (snd pair))

    identified : ∀ {P : A → Type} (r : Read A P) {x y} → Same r x → Same r y → x ≡ y
    identified miss p _ = Empty.rec p
    identified (hit _ _) p q = sym p ∙ q

  decoding : (w : W) → Dec (Σ A (λ t → emit t ≡ w))
  decoding w = decide-at w (read w) (find w)

  unique : ∀ {x y} → emit x ≡ emit y → x ≡ y
  unique {x} {y} p = identified (read (emit x)) (round x) (find (emit x) y (sym p))

decodeF : (Γ : L.Ctx) (a : L.Ty) (w : RawForm) → Dec (Σ (FormCode Γ a) (λ t → emitF t ≡ w))
decodeF Γ a = Decoder.decoding emitF (readF Γ a) roundF

decodeE : (Γ : L.Ctx) (a : L.Ty) (w : RawTerm) → Dec (Σ (ExprCode Γ a) (λ t → emitE t ≡ w))
decodeE Γ a = Decoder.decoding emitE (readE Γ a) roundE

uniqueF : {x y : FormCode Γ a} → emitF x ≡ emitF y → x ≡ y
uniqueF = Decoder.unique emitF (readF _ _) roundF

uniqueE : {x y : ExprCode Γ a} → emitE x ≡ emitE y → x ≡ y
uniqueE = Decoder.unique emitE (readE _ _) roundE
