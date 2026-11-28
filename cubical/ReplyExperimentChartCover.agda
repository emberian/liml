{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartCover where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.HLevels using (isSet×; isProp×)
open import Cubical.Foundations.Isomorphism using (iso; isProp→Iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; Dichotomyℕ; <-weaken; ≤SumLeft; ≤SumRight; ≤-antisym; ≤0→≡0)
open import Cubical.Data.Nat.Properties using (snotz; +-zero; +-comm; inj-m+; inj-+m; m+n≡n→m≡0; isSetℕ)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; head; tail)
import ReplyExperimentChartSyntax as Syntax

Point = ℕ × ℕ
L R : Point → Point
L (a , b) = a , a + b
R (a , b) = a + b , b

Left Right : Point → Type
Left = fiber L
Right = fiber R

left-order : ∀ {x} → Left x → fst x ≤ snd x
left-order ((a , b) , p) = subst (λ x → fst x ≤ snd x) p (≤SumLeft {n = a} {k = b})
right-order : ∀ {x} → Right x → snd x ≤ fst x
right-order ((a , b) , p) = subst (λ x → snd x ≤ fst x) p (≤SumRight {n = b} {k = a})

left-coordinate : ∀ {a b} → a ≤ b → Left (a , b)
left-coordinate {a} (k , p) = (a , k) , λ i → a , (+-comm a k ∙ p) i
right-coordinate : ∀ {a b} → b ≤ a → Right (a , b)
right-coordinate {b = b} (k , p) = (k , b) , λ i → p i , b

-- The comparison supplies an actual offset and its decoding equation.
-- Equality chooses L; both chart origins exist on that boundary.
cover : (x : Point) → Left x ⊎ Right x
cover (a , b) with Dichotomyℕ a b
... | inl h = inl (left-coordinate h)
... | inr h = inr (right-coordinate (<-weaken h))

no-left : Left (1 , 0) → ⊥
no-left o = snotz (≤0→≡0 (left-order o))
no-right : Right (0 , 1) → ⊥
no-right o = snotz (≤0→≡0 (right-order o))

private
  setPoint = isSet× isSetℕ isSetℕ
  monicL : (l r : Point) → L l ≡ L r → l ≡ r
  monicL (a , b) (c , d) p i = cong fst p i , offset i
    where offset = inj-m+ {m = a} (cong snd p ∙ cong (_+ d) (sym (cong fst p)))
  monicR : (l r : Point) → R l ≡ R r → l ≡ r
  monicR (a , b) (c , d) p i = offset i , cong snd p i
    where offset = inj-+m {m = b} (cong fst p ∙ cong (c +_) (sym (cong snd p)))

unique-left : (x : Point) → isProp (Left x)
unique-left x (l , p) (r , q) = Σ≡Prop (λ k → setPoint (L k) x) (monicL l r (p ∙ sym q))
unique-right : (x : Point) → isProp (Right x)
unique-right x (l , p) (r , q) = Σ≡Prop (λ k → setPoint (R k) x) (monicR l r (p ∙ sym q))

-- Boundary equations pin down both proposed coordinates and their
-- common parameter, so they can supply a compatibility obligation.
seam : (l r : Point) → L l ≡ R r → (snd l ≡ 0) × ((fst r ≡ 0) × (fst l ≡ snd r))
seam l r p = m+n≡n→m≡0 (+-comm (snd l) (fst l) ∙ cong snd p ∙ sym d)
            , m+n≡n→m≡0 (sym (cong fst p) ∙ d) , d
  where
  d : fst l ≡ snd r
  d = ≤-antisym (subst (fst l ≤_) (cong snd p) ≤SumLeft)
                (subst (snd r ≤_) (sym (cong fst p)) ≤SumRight)

diagonal : (x : Point) → Left x × Right x → fst x ≡ snd x
diagonal _ (l , r) = ≤-antisym (left-order l) (right-order r)

on-diagonal : (x : Point) → fst x ≡ snd x → Left x × Right x
on-diagonal (a , b) e = ((a , 0) , (λ i → a , (+-zero a ∙ e) i))
                       , ((0 , b) , (λ i → sym e i , b))

overlap-diagonal : (x : Point) → (Left x × Right x) ≃ (fst x ≡ snd x)
overlap-diagonal x = isoToEquiv (isProp→Iso (isProp× (unique-left x) (unique-right x))
                         (isSetℕ (fst x) (snd x)) (diagonal x) (on-diagonal x))

-- Exactly two registers carry a chart coordinate. The chart origin below
-- is itself a register vector, suitable as the input to the numeric chart.
Registers = Vec ℕ 2
encode : Point → Registers
encode (a , b) = a ∷ b ∷ []
decode : Registers → Point
decode = Syntax.coordinates
private
  rebuild : (n : ℕ) → Vec ℕ n → Vec ℕ n
  rebuild zero r = []
  rebuild (suc n) r = head r ∷ rebuild n (tail r)
  rebuild-id : ∀ {n} (r : Vec ℕ n) → rebuild n r ≡ r
  rebuild-id [] = refl
  rebuild-id (v ∷ r) = cong (v ∷_) (rebuild-id r)
encode-decode : (r : Registers) → encode (decode r) ≡ r
encode-decode = rebuild-id
point-registers : Point ≃ Registers
point-registers = isoToEquiv (iso encode decode encode-decode (λ _ → refl))

at-registers : (Point → Point) → Registers → Registers
at-registers chart r = encode (chart (decode r))
register-cover : (r : Registers) → fiber (at-registers L) r ⊎ fiber (at-registers R) r
register-cover r with cover (decode r)
... | inl (p , h) = inl (encode p , cong encode h ∙ encode-decode r)
... | inr (p , h) = inr (encode p , cong encode h ∙ encode-decode r)

left-action : (u : Registers) → Syntax.act Syntax.left u ≡ at-registers L u
left-action u = cong (Syntax.act Syntax.left) (sym (encode-decode u)) ∙ Syntax.left-pair (fst (decode u)) (snd (decode u))
right-action : (u : Registers) → Syntax.act Syntax.right u ≡ at-registers R u
right-action u = cong (Syntax.act Syntax.right) (sym (encode-decode u)) ∙ Syntax.right-pair (fst (decode u)) (snd (decode u))

syntax-cover : (r : Registers) → fiber (Syntax.act Syntax.left) r ⊎ fiber (Syntax.act Syntax.right) r
syntax-cover r with register-cover r
... | inl (u , h) = inl (u , left-action u ∙ h)
... | inr (u , h) = inr (u , right-action u ∙ h)
