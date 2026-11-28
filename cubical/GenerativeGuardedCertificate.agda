{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedCertificate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; _≟_; isSetBool; false≢true)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (_∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (yes; no)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyModel as Model
import GenerativeGuardedFamilyMeaning as Meaning

-- Only first-order choices cross a cut. An existential retains its
-- selected output; a universal has a separate optional body for each
-- output. Neither a permission proof nor a function travels with it.
data Code : Type where
  done equal : Code
  split : Code → Code → Code
  pick : Bool → Code → Code
  cases : Maybe Code → Maybe Code → Code

data Issue : Type where
  wrong-shape different : Issue
  unavailable missing-case : Bool → Issue
  in-left in-right : Issue → Issue
  in-pick in-case : Bool → Issue → Issue

data Reply (A : Type) : Type where
  ok : A → Reply A
  blocked : Issue → Reply A

module ReplayAlgebra where
  mapReply : ∀ {A B} → (A → B) → (Issue → Issue) → Reply A → Reply B
  mapReply f _ (ok x) = ok (f x)
  mapReply _ e (blocked why) = blocked (e why)

  combine : ∀ {A B C} → (A → B → C) → Reply A → Reply B → Reply C
  combine _ (blocked why) _ = blocked why
  combine _ (ok _) (blocked why) = blocked why
  combine f (ok x) (ok y) = ok (f x y)

  equality : (x y : Bool) → Reply (x ≡ y)
  equality x y with x ≟ y
  ... | yes p = ok p
  ... | no _ = blocked different

  equality-round : (x y : Bool) (h : x ≡ y) → equality x y ≡ ok h
  equality-round x y h with x ≟ y
  ... | yes p = cong ok (isSetBool _ _ p h)
  ... | no bad = rec (bad h)

  selected : ∀ {A B} (enabled bit : Bool) →
    ((enabled ≡ true) → A → B) → Reply A → Reply B
  selected false bit _ _ = blocked (unavailable bit)
  selected true bit pack child = mapReply (pack refl) (in-pick bit) child

  selected-round : ∀ {A B} (enabled bit : Bool) (pack : (enabled ≡ true) → A → B)
    (h : enabled ≡ true) (x : A) → selected enabled bit pack (ok x) ≡ ok (pack h x)
  selected-round false _ _ h _ = rec (false≢true h)
  selected-round true _ pack h x = cong (λ q → ok (pack q x)) (isSetBool _ _ refl h)

  write-slot : ∀ {A : Type} (enabled : Bool) → ((enabled ≡ true) → A) → (A → Code) → Maybe Code
  write-slot false _ _ = nothing
  write-slot true body write = just (write (body refl))

  -- Inaccessible cases can stay in an archived handler. A newly
  -- accessible case needs an actual body before that handler will open.
  read-slot : ∀ {A} (enabled bit : Bool) → Maybe Code → (Code → Reply A) →
    Reply ((enabled ≡ true) → A)
  read-slot false _ _ _ = ok (λ h → rec (false≢true h))
  read-slot true bit nothing _ = blocked (missing-case bit)
  read-slot true bit (just z) read = mapReply (λ x _ → x) (in-case bit) (read z)

  slot-round : ∀ {A} (enabled bit : Bool) (body : (enabled ≡ true) → A)
    (write : A → Code) (read : Code → Reply A) (round : ∀ x → read (write x) ≡ ok x) →
    read-slot enabled bit (write-slot enabled body write) read ≡ ok body
  slot-round false bit body _ _ _ = cong ok (funExt (λ h → rec (false≢true h)))
  slot-round true bit body write read round =
    cong (mapReply (λ x _ → x) (in-case bit)) (round (body refl)) ∙
    cong ok (funExt (λ h → cong body (isSetBool _ _ refl h)))

  new-slot : ∀ {A B : Type} (old fresh bit : Bool) (body : (old ≡ true) → A)
    (write : A → Code) (read : Code → Reply B) → old ≡ false → fresh ≡ true →
    read-slot fresh bit (write-slot old body write) read ≡ blocked (missing-case bit)
  new-slot false true _ _ _ _ _ _ = refl
  new-slot false false _ _ _ _ _ h = rec (false≢true h)
  new-slot true _ _ _ _ _ h _ = rec (false≢true (sym h))

  revoked-choice : ∀ {A B : Type} (active bit : Bool) (pack : (active ≡ true) → A → B)
    (child : Reply A) → active ≡ false → selected active bit pack child ≡ blocked (unavailable bit)
  revoked-choice false _ _ _ _ = refl
  revoked-choice true _ _ _ h = rec (false≢true (sym h))

  handler : ∀ {enabled : Bool → Bool} {A : Bool → Type}
    → ((enabled false ≡ true) → A false) → ((enabled true ≡ true) → A true)
    → (q : Σ[ b ∈ Bool ] (enabled b ≡ true)) → A (fst q)
  handler lo hi (false , h) = lo h
  handler lo hi (true , h) = hi h

  handler-η : ∀ {enabled : Bool → Bool} {A : Bool → Type}
    (f : (q : Σ[ b ∈ Bool ] (enabled b ≡ true)) → A (fst q)) →
    handler {enabled} {A} (λ h → f (false , h)) (λ h → f (true , h)) ≡ f
  handler-η f = funExt λ { (false , h) → refl ; (true , h) → refl }

open ReplayAlgebra

module At (Addr Cut Subject : Type) (live : Cut → Addr → Subject → Bool → Bool) where
  sig = Model.boolean Addr
  module S = Source.Language sig
  module Base = Meaning.Over sig Cut Subject

  table : Base.Registry
  Base.Registry.Carrier table _ = Bool
  Base.Registry.literal table b = b
  Base.Registry.Permit table c m p = Σ[ b ∈ Bool ] (live c m p b ≡ true)
  Base.Registry.read table _ _ _ = fst

  module M = Base.At table

  emit : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω) → M.Holds f c ξ → Code
  emit S.one _ _ _ = done
  emit (S.same _ _) _ _ _ = equal
  emit (S.both a b) c ξ (x , y) = split (emit a c ξ x) (emit b c ξ y)
  emit (S.ask m p b) c ξ ((v , _) , x) = pick v (emit b c (v , ξ) x)
  emit (S.each m p b) c ξ f = cases (slot false) (slot true)
    where
    slot : Bool → Maybe Code
    slot v = write-slot (live c m p v) (λ h → f (v , h)) (emit b c (v , ξ))

  reopen : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω) →
    Code → Reply (M.Holds f c ξ)
  reopen S.one _ _ done = ok tt*
  reopen (S.same x y) c ξ equal = equality (M.index x ξ) (M.index y ξ)
  reopen (S.both a b) c ξ (split x y) = combine _,_
    (mapReply (λ z → z) in-left (reopen a c ξ x))
    (mapReply (λ z → z) in-right (reopen b c ξ y))
  reopen (S.ask m p b) c ξ (pick v x) = selected (live c m p v) v (λ h z → (v , h) , z)
    (reopen b c (v , ξ) x)
  reopen (S.each m p b) c ξ (cases lo hi) =
    combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)}) (slot false lo) (slot true hi)
    where
    slot : (v : Bool) → Maybe Code → Reply ((live c m p v ≡ true) → M.Holds b c (v , ξ))
    slot v s = read-slot (live c m p v) v s (reopen b c (v , ξ))
  reopen _ _ _ _ = blocked wrong-shape

  -- This recovers the particular semantic proof, including the branch
  -- selected at every nested existential even inside a universal.
  round : ∀ {Ω} (f : S.Family Subject Ω) (c : Cut) (ξ : M.Values Ω) (h : M.Holds f c ξ) →
    reopen f c ξ (emit f c ξ h) ≡ ok h
  round S.one c ξ h = refl
  round (S.same x y) c ξ h = equality-round (M.index x ξ) (M.index y ξ) h
  round (S.both a b) c ξ (x , y) i = combine _,_
    (mapReply (λ z → z) in-left (round a c ξ x i))
    (mapReply (λ z → z) in-right (round b c ξ y i))
  round (S.ask m p b) c ξ ((v , h) , x) = cong (selected (live c m p v) v pack) (round b c (v , ξ) x)
    ∙ selected-round (live c m p v) v pack h x
    where pack = λ q z → (v , q) , z
  round (S.each m p b) c ξ f =
    cong₂ (combine (handler {live c m p} {λ v → M.Holds b c (v , ξ)})) (slot false) (slot true)
    ∙ cong ok (handler-η {live c m p} {λ v → M.Holds b c (v , ξ)} f)
    where
    slot : (v : Bool) → read-slot (live c m p v) v
      (write-slot (live c m p v) (λ h → f (v , h)) (emit b c (v , ξ))) (reopen b c (v , ξ))
      ≡ ok (λ h → f (v , h))
    slot v = slot-round (live c m p v) v (λ h → f (v , h))
      (emit b c (v , ξ)) (reopen b c (v , ξ)) (round b c (v , ξ))

  -- Revoking the selected grant rejects that existential witness even
  -- if the receiver could construct a different witness on another bit.
  revoked : ∀ {Ω} m p (b : S.Family Subject (S.result m ∷ Ω))
    old fresh ξ (h : M.Holds (S.ask m p b) old ξ) → live fresh m p (fst (fst h)) ≡ false →
    reopen (S.ask m p b) fresh ξ (emit (S.ask m p b) old ξ h) ≡ blocked (unavailable (fst (fst h)))
  revoked m p b old fresh ξ ((v , _) , x) = revoked-choice (live fresh m p v) v
    (λ g y → (v , g) , y) (reopen b fresh (v , ξ) (emit b old (v , ξ) x))

  -- For an arbitrary archived handler, adding a formerly unavailable
  -- output yields a precise case hole. The checker visits false first.
  -- The true-hole law allows the false case to contain a dependent body
  -- with its own grants that may themselves have changed between cuts.
  module Growth {Ω} (m : Addr) (p : Subject) (b : S.Family Subject (S.result m ∷ Ω))
    (old fresh : Cut) (ξ : M.Values Ω) (h : M.Holds (S.each m p b) old ξ) where

    private
      old-slot : Bool → Maybe Code
      old-slot v = write-slot (live old m p v) (λ g → h (v , g)) (emit b old (v , ξ))

    branch : (v : Bool) → Reply ((live fresh m p v ≡ true) → M.Holds b fresh (v , ξ))
    branch v = read-slot (live fresh m p v) v (old-slot v) (reopen b fresh (v , ξ))

    gap : (v : Bool) → live old m p v ≡ false → live fresh m p v ≡ true → branch v ≡ blocked (missing-case v)
    gap v = new-slot (live old m p v) (live fresh m p v) v (λ g → h (v , g))
      (emit b old (v , ξ)) (reopen b fresh (v , ξ))

    checked = reopen (S.each m p b) fresh ξ (emit (S.each m p b) old ξ h)

    missing-low : live old m p false ≡ false → live fresh m p false ≡ true →
      checked ≡ blocked (missing-case false)
    missing-low absent granted = cong (λ l → combine
      (handler {live fresh m p} {λ v → M.Holds b fresh (v , ξ)}) l (branch true)) (gap false absent granted)

    missing-high : ∀ {low} → branch false ≡ ok low →
      live old m p true ≡ false → live fresh m p true ≡ true → checked ≡ blocked (missing-case true)
    missing-high low-ok absent granted = cong₂ (combine
      (handler {live fresh m p} {λ v → M.Holds b fresh (v , ξ)})) low-ok (gap true absent granted)
