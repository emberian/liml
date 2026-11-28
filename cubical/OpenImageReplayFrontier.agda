{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageReplayFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (++-assoc; ++-unit-r)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Maybe.Properties using (¬nothing≡just; just-inj)
open import Cubical.Data.Empty as Empty using (⊥)
open import OpenImageMachine using (bad; value; wrote; denied)
open import OpenImageSyntax
open import OpenImageReplay using (advance; follow; Supported; Scan; retained; oldPC; newPC; prefix-fit)
import OpenImageFrontier

private
  inspect : ∀ {ℓ} {A : Type ℓ} (x : A) → Σ[ y ∈ A ] x ≡ y
  inspect x = x , refl

  key-equal : (a b : ℕ) → (a == b) ≡ true → a ≡ b
  key-equal zero zero h = refl
  key-equal zero (suc _) h = Empty.rec (false≢true h)
  key-equal (suc _) zero h = Empty.rec (false≢true h)
  key-equal (suc a) (suc b) h = cong suc (key-equal a b h)

  choose : Bool → ℕ → Maybe ℕ
  choose true n = just n
  choose false n = nothing

  decode-edge : Maybe Op → Event → Maybe ℕ
  decode-edge (just (ask key rows d)) (q , v) = choose (key == q) (dispatch (fst v) rows d)
  decode-edge _ _ = nothing

  edge-at : (code : Code) (pc : ℕ) (e : Event) → advance code pc e ≡ decode-edge (atPC code pc) e
  edge-at code pc (q , v) with atPC code pc
  ... | nothing = refl
  ... | just (stop _ _ _) = refl
  ... | just (put _ _ _ _) = refl
  ... | just (ask k rows d) with k == q
  ...   | true = refl
  ...   | false = refl

  AskEdge : Maybe Op → Event → ℕ → Type
  AskEdge op (q , a) next = Σ[ rows ∈ List (ℕ × ℕ) ] Σ[ d ∈ ℕ ]
                             ((op ≡ just (ask q rows d)) × (dispatch (fst a) rows d ≡ next))

  recover-edge : ∀ op e j → decode-edge op e ≡ just j → AskEdge op e j
  recover-edge nothing e j h = Empty.rec (¬nothing≡just h)
  recover-edge (just (stop _ _ _)) e j h = Empty.rec (¬nothing≡just h)
  recover-edge (just (put _ _ _ _)) e j h = Empty.rec (¬nothing≡just h)
  recover-edge (just (ask k rows d)) (q , a) j h with inspect (k == q)
  ... | false , p = Empty.rec (¬nothing≡just (sym (cong (λ b → choose b dst) p) ∙ h))
    where dst = dispatch (fst a) rows d
  ... | true , p = rows , d , cong (λ z → just (ask z rows d)) (key-equal k q p) ,
                    just-inj dst j (sym (cong (λ b → choose b dst) p) ∙ h)
    where dst = dispatch (fst a) rows d

module Table (code : Code) (facts : Tape) (grants : List ℕ) where
  module F = OpenImageFrontier.Image (λ _ q → findKey q facts) (λ _ g → hasGrant g grants) code
  module M = F.M

  private
    decode : (pc : ℕ) (t : Tape) → Maybe Op → M.Turn t
    decode pc t nothing = M.at bad
    decode pc t (just (stop b l c)) = M.at (value pc (evaluate b l c t))
    decode pc t (just (ask k rows d)) = M.lookup-turn t pc k rows d (findKey k facts) refl
    decode pc t (just (put g b l c)) with hasGrant g grants
    ... | true = M.at (wrote pc g (evaluate b l c t))
    ... | false = M.at (denied pc g)

    step-at : (pc : ℕ) (t : Tape) → M.step code pc t ≡ decode pc t (atPC code pc)
    step-at pc t with atPC code pc
    ... | nothing = refl
    ... | just (stop _ _ _) = refl
    ... | just (ask q arms d) = refl
    ... | just (put g b l c) with hasGrant g grants
    ...   | true = refl
    ...   | false = refl

    continue : (n pc : ℕ) (t : Tape) → M.Turn t → F.Snapshot
    continue n pc t (M.at _) = t , pc
    continue n pc t (M.move q arms d a) =
      F.checkpoint n (dispatch (fst (fst a)) arms d) (recordEvent t q (fst a))

    resume-step : (n pc : ℕ) (t : Tape) → F.checkpoint (suc n) pc t ≡ continue n pc t (M.step code pc t)
    resume-step n pc t with M.step code pc t
    ... | M.at _ = refl
    ... | M.move _ _ _ _ = refl

    answered : (n i j : ℕ) (t : Tape) (q : ℕ) (v : Reply) →
      advance code i (q , v) ≡ just j → (adm : findKey q facts ≡ just v) →
      F.checkpoint (suc n) i t ≡ F.checkpoint n j (recordEvent t q v)
    answered n i j t q v edge adm with recover-edge (atPC code i) (q , v) j
                                                 (sym (edge-at code i (q , v)) ∙ edge)
    ... | rows , d , at , reaches =
      resume-step n i t ∙ cong (continue n i t) (step-at i t ∙ cong (decode i t) at ∙
          (λ u → M.lookup-turn t i q rows d (adm u) (λ k → adm (u ∧ k))))
      ∙ cong (λ pc → F.checkpoint n pc (recordEvent t q v)) reaches

    proceed : Tape → Maybe ℕ → Maybe ℕ
    proceed word nothing = nothing
    proceed word (just addr) = follow code addr word

    follow-step : (p : ℕ) (head : Event) (word : Tape) →
      follow code p (head ∷ word) ≡ proceed word (advance code p head)
    follow-step p head word with advance code p head
    ... | nothing = refl
    ... | just addr = refl

  -- A successful control replay and current evidence determine every
  -- target interaction. The destination includes the full addressed
  -- tape and its clock marks, even for a nonempty starting history.
  supported-prefix : (p : ℕ) (initial word : Tape) (e : ℕ) →
    follow code p word ≡ just e → Supported facts word →
    F.checkpoint (length word) p initial ≡ (initial ++ word , e)
  supported-prefix p initial [] e run evidence i =
    sym (++-unit-r initial) i , just-inj p e run i
  supported-prefix p initial ((q , v) ∷ word) e run (adm , supports) with inspect (advance code p (q , v))
  ... | nothing , fails = Empty.rec (¬nothing≡just (sym (follow-step p (q , v) word
                                               ∙ cong (proceed word) fails) ∙ run))
  ... | just next , ok = answered (length word) p next initial q v ok adm
      ∙ supported-prefix next (recordEvent initial q v) word e
          (sym (follow-step p (q , v) word ∙ cong (proceed word) ok) ∙ run) supports
      ∙ cong (_, e) (++-assoc initial ((q , v) ∷ []) word)

module Dual {old new : Code} {facts : Tape} {i j : ℕ} {t : Tape}
            (s : Scan old new facts i j t) (grants : List ℕ) where
  module Source = Table old facts grants
  module Target = Table new facts grants

  -- A rejected row is excluded by the loader. Even in that case both
  -- interpreted images reach the same stored prefix, at their own PCs.
  source-site : (initial : Tape) →
    Source.F.checkpoint (length (retained s)) i initial ≡ (initial ++ retained s , oldPC s)
  source-site initial = Source.supported-prefix i initial (retained s) (oldPC s)
                                      (fst (prefix-fit s)) (snd (snd (prefix-fit s)))

  target-site : (initial : Tape) →
    Target.F.checkpoint (length (retained s)) j initial ≡ (initial ++ retained s , newPC s)
  target-site initial = Target.supported-prefix j initial (retained s) (newPC s)
                                      (fst (snd (prefix-fit s))) (snd (snd (prefix-fit s)))
