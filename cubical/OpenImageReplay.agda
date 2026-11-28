{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageReplay where

open import Cubical.Foundations.Prelude
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Bool.Base using (false; true) renaming (_≟_ to boolEq)
open import Cubical.Data.List.Base using ([]; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Maybe.Properties using (discreteMaybe; ¬nothing≡just)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import OpenImageSyntax

advance : Code → ℕ → Event → Maybe ℕ
advance code i (q , a) with atPC code i
... | nothing = nothing
... | just (stop _ _ _) = nothing
... | just (put _ _ _ _) = nothing
... | just (ask k rows d) with k == q
...   | true = just (dispatch (fst a) rows d)
...   | false = nothing

private
  bind? : ∀ {a b} {A : Type a} {B : Type b} → Maybe A → (A → Maybe B) → Maybe B
  bind? nothing k = nothing
  bind? (just x) k = k x

follow : Code → ℕ → Tape → Maybe ℕ
follow code i [] = just i
follow code i (e ∷ t) = bind? (advance code i e) (λ j → follow code j t)

Admits : Tape → Event → Type
Admits facts (q , v) = findKey q facts ≡ just v

Supported : Tape → Tape → Type
Supported facts [] = Unit
Supported facts (e ∷ t) = Admits facts e × Supported facts t

-- Each code table has its own address space. Only questions and their
-- entire receipts, including clock marks, have to agree on this prefix.
Fit : Code → Code → Tape → ℕ → ℕ → Tape → ℕ → ℕ → Type
Fit old new facts i j t a b =
  (follow old i t ≡ just a) × (follow new j t ≡ just b) × Supported facts t

data Scan (old new : Code) (facts : Tape) (i j : ℕ) : Tape → Type where
  end : Scan old new facts i j []
  oldChanged : ∀ {e t} → advance old i e ≡ nothing → Scan old new facts i j (e ∷ t)
  newChanged : ∀ {e t a} → advance old i e ≡ just a → advance new j e ≡ nothing →
               Scan old new facts i j (e ∷ t)
  revoked : ∀ {e t a b} → advance old i e ≡ just a → advance new j e ≡ just b →
            ¬ Admits facts e → Scan old new facts i j (e ∷ t)
  keep : ∀ {e t a b} → advance old i e ≡ just a → advance new j e ≡ just b →
         Admits facts e → Scan old new facts a b t → Scan old new facts i j (e ∷ t)

private
  inspect : ∀ {ℓ} {A : Type ℓ} (x : A) → Σ[ y ∈ A ] x ≡ y
  inspect x = x , refl

admits? : (facts : Tape) (e : Event) → Dec (Admits facts e)
admits? facts (q , v) = discreteMaybe (discreteΣ discreteℕ (λ _ → boolEq)) (findKey q facts) (just v)

validate : (old new : Code) (facts : Tape) (i j : ℕ) (t : Tape) → Scan old new facts i j t
validate old new facts i j [] = end
validate old new facts i j (e ∷ t) with inspect (advance old i e)
... | nothing , h = oldChanged h
... | just a , h with inspect (advance new j e)
...   | nothing , k = newChanged h k
...   | just b , k with admits? facts e
...     | no reject = revoked h k reject
...     | yes proof = keep h k proof (validate old new facts a b t)

module _ {old new : Code} {facts : Tape} where
  retained : ∀ {i j t} → Scan old new facts i j t → Tape
  retained end = []
  retained (oldChanged _) = []
  retained (newChanged _ _) = []
  retained (revoked _ _ _) = []
  retained (keep {e = e} _ _ _ rest) = e ∷ retained rest

  remaining : ∀ {i j t} → Scan old new facts i j t → Tape
  remaining end = []
  remaining {t = e ∷ t} (oldChanged _) = e ∷ t
  remaining {t = e ∷ t} (newChanged _ _) = e ∷ t
  remaining {t = e ∷ t} (revoked _ _ _) = e ∷ t
  remaining (keep _ _ _ rest) = remaining rest

  split : ∀ {i j t} (d : Scan old new facts i j t) → retained d ++ remaining d ≡ t
  split end = refl
  split (oldChanged _) = refl
  split (newChanged _ _) = refl
  split (revoked _ _ _) = refl
  split (keep {e = e} _ _ _ rest) = cong (e ∷_) (split rest)

  sites : ∀ {i j t} → Scan old new facts i j t → ℕ × ℕ
  sites {i} {j} end = i , j
  sites {i} {j} (oldChanged _) = i , j
  sites {i} {j} (newChanged _ _) = i , j
  sites {i} {j} (revoked _ _ _) = i , j
  sites (keep _ _ _ rest) = sites rest

  oldPC newPC : ∀ {i j t} → Scan old new facts i j t → ℕ
  oldPC s = fst (sites s)
  newPC s = snd (sites s)

  complete : ∀ {i j t} → Scan old new facts i j t → Type
  complete end = Unit
  complete (oldChanged _) = ⊥
  complete (newChanged _ _) = ⊥
  complete (revoked _ _ _) = ⊥
  complete (keep _ _ _ rest) = complete rest

  private
    step : ∀ c i {e a} t → advance c i e ≡ just a → follow c i (e ∷ t) ≡ follow c a t
    step c i t p = cong (λ u → bind? u (λ a → follow c a t)) p
    failed : ∀ c i {e} t → advance c i e ≡ nothing → follow c i (e ∷ t) ≡ nothing
    failed c i t p = cong (λ u → bind? u (λ a → follow c a t)) p

    lift-step : ∀ {i j e s a b u v} → advance old i e ≡ just a → advance new j e ≡ just b →
      Admits facts e → Fit old new facts a b s u v → Fit old new facts i j (e ∷ s) u v
    lift-step {i} {j} {e} {s} h k f (x , y , z) =
      (step old i {e} s h ∙ x) , (step new j {e} s k ∙ y) , f , z

  prefix-fit : ∀ {i j t} (s : Scan old new facts i j t) →
    Fit old new facts i j (retained s) (oldPC s) (newPC s)
  prefix-fit end = refl , refl , tt
  prefix-fit (oldChanged _) = refl , refl , tt
  prefix-fit (newChanged _ _) = refl , refl , tt
  prefix-fit (revoked _ _ _) = refl , refl , tt
  prefix-fit (keep {e = e} h k f rest) = lift-step {e = e} h k f (prefix-fit rest)

  accept : ∀ {i j t} (s : Scan old new facts i j t) → complete s →
    Fit old new facts i j t (oldPC s) (newPC s)
  accept end _ = refl , refl , tt
  accept (oldChanged _) ()
  accept (newChanged _ _) ()
  accept (revoked _ _ _) ()
  accept (keep {e = e} h k f rest) full = lift-step {e = e} h k f (accept rest full)

  recover : ∀ {i j t u v} (s : Scan old new facts i j t) → Fit old new facts i j t u v → complete s
  recover end ok = tt
  recover {i} {t = e ∷ t} (oldChanged h) (x , y , z) =
    ¬nothing≡just (sym (failed old i {e} t h) ∙ x)
  recover {j = j} {t = e ∷ t} (newChanged h k) (x , y , z) =
    ¬nothing≡just (sym (failed new j {e} t k) ∙ y)
  recover (revoked _ _ f) ok = f (fst (snd (snd ok)))
  recover {i} {j} {t = e ∷ t} (keep h k f rest) (x , y , _ , z) =
    recover rest ((sym (step old i {e} t h) ∙ x) , (sym (step new j {e} t k) ∙ y) , z)

  -- No extension by even one event is possible at the first rejected
  -- position. This certifies maximality also on unsuccessful loading.
  Blocked : ℕ → ℕ → Tape → Type
  Blocked i j [] = Unit
  Blocked i j (e ∷ t) = ∀ a b → ¬ Fit old new facts i j (e ∷ []) a b

  first-failure : ∀ {i j t} (s : Scan old new facts i j t) → Blocked (oldPC s) (newPC s) (remaining s)
  first-failure end = tt
  first-failure {i} (oldChanged {e} h) a b (x , y , z) =
    ¬nothing≡just (sym (failed old i {e} [] h) ∙ x)
  first-failure {j = j} (newChanged {e} h k) a b (x , y , z) =
    ¬nothing≡just (sym (failed new j {e} [] k) ∙ y)
  first-failure (revoked _ _ f) a b (x , y , p , z) = f p
  first-failure (keep _ _ _ rest) = first-failure rest

  full-tape : ∀ {i j t} (s : Scan old new facts i j t) → complete s → retained s ≡ t
  full-tape end _ = refl
  full-tape (oldChanged _) ()
  full-tape (newChanged _ _) ()
  full-tape (revoked _ _ _) ()
  full-tape (keep {e = e} _ _ _ rest) full = cong (e ∷_) (full-tape rest full)

  accepted-clock : ∀ {i j t} (s : Scan old new facts i j t) →
    complete s → clock (retained s) ≡ clock t
  accepted-clock s full = cong clock (full-tape s full)

data Verdict : Type where
  loaded : ℕ → ℕ → Verdict
  changed stale : ℕ → Verdict

report : ∀ {old new facts i j t} → ℕ → Scan old new facts i j t → Verdict
report {i = i} {j} n end = loaded i j
report n (oldChanged _) = changed n
report n (newChanged _ _) = changed n
report n (revoked _ _ _) = stale n
report n (keep _ _ _ rest) = report (suc n) rest

-- Numeric projection of the certified fold shares oi_load's result,
-- position, and prefix convention. Neither replay assigns write authority.
load : Code → Code → Tape → ℕ → ℕ → ℕ → Tape → Verdict × Tape
load old new facts i j n t = report n s , retained s
  where s = validate old new facts i j t

-- A compiler may reallocate every program counter. Agreement is required
-- only on transitions present in the old table. Extra defined transitions
-- in the edited program therefore cannot invalidate an archived prefix.
module Relocate (old new : Code) (ren : ℕ → ℕ)
                (edge : ∀ i e j → advance old i e ≡ just j →
                                  advance new (ren i) e ≡ just (ren j)) where
  follows : (i : ℕ) (t : Tape) (a : ℕ) → follow old i t ≡ just a →
            follow new (ren i) t ≡ just (ren a)
  follows i [] a history = cong (λ p → just (ren p)) (just-inj _ _ history)
    where open import Cubical.Data.Maybe.Properties using (just-inj)
  follows i (e ∷ t) a history with inspect (advance old i e)
  ... | nothing , p = Empty.rec (¬nothing≡just
        (sym (cong (λ u → bind? u (λ j → follow old j t)) p) ∙ history))
  ... | just j , p =
    cong (λ u → bind? u (λ j′ → follow new j′ t)) (edge i e j p) ∙
    follows j t a (sym (cong (λ u → bind? u (λ k → follow old k t)) p) ∙ history)

  relocates : (facts : Tape) (i : ℕ) (t : Tape) (a : ℕ) → follow old i t ≡ just a →
              Supported facts t → complete (validate old new facts i (ren i) t)
  relocates facts i t a h supports =
    recover (validate old new facts i (ren i) t) (h , follows i t a h , supports)

-- Revalidating a full archive at a later or incomparable cut fixes its
-- two control runs. Exactly the supported event family has to be renewed.
module Recheck {old new : Code} {earlier later : Tape} {i j : ℕ} {t : Tape}
               (saved : Scan old new earlier i j t) (ok : complete saved) where
  now = validate old new later i j t

  requires : complete now → Supported later t
  requires full = snd (snd (accept now full))

  suffices : Supported later t → complete now
  suffices supported =
    let p , q , _ = accept saved ok in recover now (p , q , supported)

  unchanged-sites : (full : complete now) → sites now ≡ sites saved
  unchanged-sites full k =
    let p , q , _ = accept now full
        u , v , _ = accept saved ok in
    just-inj _ _ (sym p ∙ u) k , just-inj _ _ (sym q ∙ v) k
    where open import Cubical.Data.Maybe.Properties using (just-inj)

-- Composing regrafts retains the whole common history. The second cut
-- adjudicates its evidence. The two local name spaces can change at
-- both crossings, while the observed middle execution is determined.
module Compose {old middle new : Code} {first second : Tape} {i j k : ℕ} {t : Tape}
               (left : Scan old middle first i j t) (right : Scan middle new second j k t)
               (l : complete left) (r : complete right) where
  joined = validate old new second i k t

  middle-site : newPC left ≡ oldPC right
  middle-site = just-inj _ _ (sym (fst (snd (accept left l))) ∙ fst (accept right r))
    where open import Cubical.Data.Maybe.Properties using (just-inj)

  accepted : complete joined
  accepted = recover joined (fst (accept left l) , snd (accept right r))

  joined-sites : sites joined ≡ (oldPC left , newPC right)
  joined-sites u =
    let p , q , _ = accept joined accepted in
    just-inj _ _ (sym p ∙ fst (accept left l)) u ,
    just-inj _ _ (sym q ∙ fst (snd (accept right r))) u
    where open import Cubical.Data.Maybe.Properties using (just-inj)
