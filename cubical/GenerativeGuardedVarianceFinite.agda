{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedVarianceFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua; ua-gluePt)
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; _≟_; isSetBool; false≢true; true≢false)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (Dec; no; yes)
import GenerativeGuardedFamilyModel as Model
import GenerativeGuardedCertificate as Cert
import GenerativeGuardedVariance as Variance
import GenerativeGuardedVarianceWitness as Witness

private
  Grants : (Bool → Bool) → Type
  Grants live = Σ[ bit ∈ Bool ] live bit ≡ true

  some-at : (enabled : Bool) (P : enabled ≡ true → Type₁) → ((g : enabled ≡ true) → Dec (P g)) →
    Dec (Σ (enabled ≡ true) P)
  some-at false P step = no (λ x → false≢true (fst x))
  some-at true P step with step refl
  ... | yes proof = yes (refl , proof)
  ... | no bad = no (λ { (g , h) → bad (subst P (isSetBool _ _ g refl) h) })

  every-at : (enabled : Bool) (P : enabled ≡ true → Type₁) → ((g : enabled ≡ true) → Dec (P g)) →
    Dec ((g : enabled ≡ true) → P g)
  every-at false P step = yes (λ g → rec (false≢true g))
  every-at true P step with step refl
  ... | yes proof = yes (λ g → subst P (isSetBool _ _ refl g) proof)
  ... | no bad = no (λ f → bad (f refl))

  some : (live : Bool → Bool) (P : Grants live → Type₁) →
    ((g : Grants live) → Dec (P g)) → Dec (Σ (Grants live) P)
  some live P step with some-at (live false) (λ g → P (false , g)) (λ g → step (false , g))
  ... | yes (g , h) = yes ((false , g) , h)
  ... | no low with some-at (live true) (λ g → P (true , g)) (λ g → step (true , g))
  ...   | yes (g , h) = yes ((true , g) , h)
  ...   | no high = no (λ { ((false , g) , h) → low (g , h) ; ((true , g) , h) → high (g , h) })

  every : (live : Bool → Bool) (P : Grants live → Type₁) →
    ((g : Grants live) → Dec (P g)) → Dec ((g : Grants live) → P g)
  every live P step with every-at (live false) (λ g → P (false , g)) (λ g → step (false , g))
  ... | no bad = no (λ f → bad (λ g → f (false , g)))
  ... | yes low with every-at (live true) (λ g → P (true , g)) (λ g → step (true , g))
  ...   | no bad = no (λ f → bad (λ g → f (true , g)))
  ...   | yes high = yes (λ { (false , g) → low g ; (true , g) → high g })

module Over (Addr Operand : Type) where
  sig = Model.boolean Addr
  module V = Variance.Over sig Operand
  module F = Witness.Over sig Operand
  module S = V.S

  record Site (Ω : List S.Sort) : Type₁ where
    constructor site
    field
      Cut Paid : Type
      live : Cut → Addr → Paid → Bool → Bool
      cut : Cut
      realize : Operand → Paid
    module Proof = Cert.At Addr Cut Paid live
    field values : Proof.M.Values Ω

  open Site

  view : ∀ {Ω} → Site Ω → V.Frame Ω
  view s = V.frame (Cut s) (Paid s) (Proof.table s) (cut s) (realize s) (values s)

  private
    enabled : ∀ {Ω} → Site Ω → Addr → Operand → Bool → Bool
    enabled s m p = live s (cut s) m (realize s p)

    child : ∀ {Ω} (s : Site Ω) (m : Addr) (p : Operand) → Grants (enabled s m p) → Site (S.result m ∷ Ω)
    child s m p g = site (Cut s) (Paid s) (live s) (cut s) (realize s) (fst g , values s)

    ends : Bool → Bool → V.Endpoints
    ends a b = Bool , a , b

    swap : ∀ a b → ends a b ≡ ends (not a) (not b)
    swap a b i = ua notEquiv i , ua-gluePt notEquiv i a , ua-gluePt notEquiv i b

    -- A path may use either automorphism of Bool. Its action must still
    -- preserve and reflect equality between the endpoints. The diagonal
    -- and off-diagonal pairs are exactly the two orbits.
    eq-to-ne : ∀ {a b c d} → a ≡ b → (c ≡ d → ⊥) → Dec (ends a b ≡ ends c d)
    eq-to-ne h bad = no (λ p → bad (subst V.equation p h))
    ne-to-eq : ∀ {a b c d} → (a ≡ b → ⊥) → c ≡ d → Dec (ends a b ≡ ends c d)
    ne-to-eq bad h = no (λ p → bad (subst V.equation (sym p) h))

    compare : (a b c d : Bool) → Dec (ends a b ≡ ends c d)
    compare false false false false = yes refl
    compare false false false true  = eq-to-ne refl false≢true
    compare false false true  false = eq-to-ne refl true≢false
    compare false false true  true  = yes (swap false false)
    compare false true  false false = ne-to-eq false≢true refl
    compare false true  false true  = yes refl
    compare false true  true  false = yes (swap false true)
    compare false true  true  true  = ne-to-eq false≢true refl
    compare true  false false false = ne-to-eq true≢false refl
    compare true  false false true  = yes (swap true false)
    compare true  false true  false = yes refl
    compare true  false true  true  = ne-to-eq true≢false refl
    compare true  true  false false = yes (swap true true)
    compare true  true  false true  = eq-to-ne refl false≢true
    compare true  true  true  false = eq-to-ne refl true≢false
    compare true  true  true  true  = yes refl

  decide : ∀ {Ω} (f : S.Family Operand Ω) (x y : Site Ω) (h : V.Frame.At (view x) f) →
    Dec (F.Focus f (view x) (view y) h)
  decide S.one x y h = yes tt*
  decide (S.same a b) x y h = compare (at x a) (at x b) (at y a) (at y b)
    where at = λ s i → Proof.M.index s i (values s)
  decide (S.both a b) x y (h , k) with decide a x y h
  ... | no bad = no (λ r → bad (fst r))
  ... | yes left with decide b x y k
  ...   | no bad = no (λ r → bad (snd r))
  ...   | yes right = yes (left , right)
  decide (S.ask m p b) x y (g , h) = some (enabled y m p)
    (λ t → F.Focus b (view (child x m p g)) (view (child y m p t)) h)
    (λ t → decide b (child x m p g) (child y m p t) h)
  decide (S.each m p b) x y k = every (enabled y m p)
    (λ t → Σ[ g ∈ Grants (enabled x m p) ] F.Focus b (view (child x m p g)) (view (child y m p t)) (k g))
    (λ t → some (enabled x m p)
      (λ g → F.Focus b (view (child x m p g)) (view (child y m p t)) (k g))
      (λ g → decide b (child x m p g) (child y m p t) (k g)))

  replay : ∀ {Ω} (s : Site Ω) (f : S.Family Operand Ω) → Cert.Code → Cert.Reply (V.Frame.At (view s) f)
  replay s f = Proof.reopen s (S.map-family (realize s) f) (cut s) (values s)

  emit : ∀ {Ω} (s : Site Ω) (f : S.Family Operand Ω) → V.Frame.At (view s) f → Cert.Code
  emit s f = Proof.emit s (S.map-family (realize s) f) (cut s) (values s)

  replay-emit : ∀ {Ω} (s : Site Ω) (f : S.Family Operand Ω) (h : V.Frame.At (view s) f) →
    replay s f (emit s f h) ≡ Cert.ok h
  replay-emit s f = Proof.round s (S.map-family (realize s) f) (cut s) (values s)

  -- A failed search refutes structural migration of this very proof.
  -- Success binds the transmitted code to the proof produced by its
  -- migration. Both replay equations concern the independent providers.
  data Result {Ω} (f : S.Family Operand Ω) (x y : Site Ω) (code : Cert.Code) : Type₁ where
    unreadable : (e : Cert.Issue) → replay x f code ≡ Cert.blocked e → Result f x y code
    unmatched : (h : V.Frame.At (view x) f) → replay x f code ≡ Cert.ok h →
      (F.Focus f (view x) (view y) h → ⊥) → Result f x y code
    moved : (h : V.Frame.At (view x) f) → replay x f code ≡ Cert.ok h →
      (r : F.Focus f (view x) (view y) h) (out : Cert.Code) →
      replay y f out ≡ Cert.ok (F.run f (view x) (view y) h r) → Result f x y code

  migrate : ∀ {Ω} (f : S.Family Operand Ω) (x y : Site Ω) (code : Cert.Code) → Result f x y code
  migrate f x y code = dispatch (replay x f code) refl
    where
    dispatch : (reply : Cert.Reply (V.Frame.At (view x) f)) → replay x f code ≡ reply → Result f x y code
    dispatch (Cert.blocked e) q = unreadable e q
    dispatch (Cert.ok h) q with decide f x y h
    ... | no bad = unmatched h q bad
    ... | yes r = moved h q r (emit y f out) (replay-emit y f out)
      where out = F.run f (view x) (view y) h r

  identity-code : ∀ {Ω} (f : S.Family Operand Ω) (x : Site Ω) (h : V.Frame.At (view x) f) →
    emit x f (F.run f (view x) (view x) h (F.identity f (view x) h)) ≡ emit x f h
  identity-code f x h = cong (emit x f) (F.run-id f (view x) h)

  compose-code : ∀ {Ω} (f : S.Family Operand Ω) (x y z : Site Ω) (h : V.Frame.At (view x) f)
    (r : F.Focus f (view x) (view y) h) (s : F.Focus f (view y) (view z) (F.run f (view x) (view y) h r)) →
    emit z f (F.run f (view x) (view z) h (F.compose f (view x) (view y) (view z) h r s))
    ≡ emit z f (F.run f (view y) (view z) (F.run f (view x) (view y) h r) s)
  compose-code f x y z h r s = cong (emit z f) (F.run-compose f (view x) (view y) (view z) h r s)
