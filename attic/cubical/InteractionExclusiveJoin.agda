{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionExclusiveJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Empty.Base using (⊥) renaming (rec to absurd)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; snotz)
open import Cubical.Data.Sigma using (_×_; Σ-contractFst; Σ-cong-equiv-snd;
  Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import InteractionCompilation as C
import InteractionOwnedTurn as O
import ResidentProtocol as RP

-- All branches describe one prospective event at one head. Each branch
-- may have its own program, history, admissibility test and result fiber.
-- The index I can be infinite. A family of branch proposals supplies a
-- particular proposal at *each* index.
module Reconcile {u d a i b} (U : Type u) (Grant : Type d)
  (L : U → Type a) (I : Type i) (R : I → U → Type b) where
  Left = Σ U L
  Right = (i : I) → Σ U (R i)
  Branches = Left × Right
  Joined = Σ[ l ∈ Left ] (Grant × ((i : I) → R i (fst l)))

  Residual : Branches → Type (ℓ-max d (ℓ-max i u))
  Residual (l , rs) = Grant × ((i : I) → fst l ≡ fst (rs i))

  restrict : Joined → Branches
  restrict ((x , l) , grant , rs) = (x , l) , (λ i → x , rs i)

  private
    compare-one : (x : U) (j : I) → R j x ≃
      (Σ[ r ∈ Σ U (R j) ] x ≡ fst r)
    compare-one x j = invEquiv (Σ-contractFst {B = λ s → R j (fst s)} (isContrSingl x))
      ∙ₑ isoToEquiv (iso (λ { ((v , p) , r) → (v , r) , p })
                         (λ { ((v , r) , p) → (v , p) , r }) (λ _ → refl) (λ _ → refl))

    at-anchor : (l : Left) → (Grant × ((j : I) → R j (fst l))) ≃
      (Σ[ rs ∈ Right ] Residual (l , rs))
    at-anchor l = Σ-cong-equiv-snd (λ _ → equivΠCod (compare-one (fst l)))
      ∙ₑ isoToEquiv (iso
        (λ { (g , f) → (λ j → fst (f j)) , g , (λ j → snd (f j)) })
        (λ { (rs , g , ps) → g , (λ j → rs j , ps j) })
        (λ _ → refl) (λ _ → refl))

  layout : Joined ≃ Σ Branches Residual
  layout = Σ-cong-equiv-snd at-anchor ∙ₑ isoToEquiv (iso
    (λ { (l , rs , g) → (l , rs) , g }) (λ { ((l , rs) , g) → l , rs , g })
    (λ _ → refl) (λ _ → refl))

  -- Fix all of the proposed events AND their local witnesses. The exact
  -- remaining data include only one consent and a path per other branch
  -- to the anchor's event. No set truncation or global choice is used.
  exact : (c : Branches) → fiber restrict c ≃ Residual c
  exact c = Σ-cong-equiv-fst {B = λ d → fst d ≡ c} layout
            ∙ₑ invEquiv (fiberProjEquiv Branches Residual c)

-- At a trusted origin the current owner can hand off the endpoint while
-- preserving its precise session register. A grant is supplied by policy
-- at this head. A read-only citation of an older head supplies no such datum.
module At {ℓ r d} {S : RP.Signature ℓ ℓ ℓ} (P : C.ProcessCode S)
          (key : ℕ) (Raw : Type r) (live : O.Session.Frame P → Bool)
          (decode : (x : O.Session.Frame P) → Raw → Maybe (O.Session.Input P x))
          (Grant : O.Head (O.Session.Frame P) → ℕ → Type d) where
  private module M = O.Session P
  private module A = M.Accepted key Raw live decode
  Head = O.Head M.Frame

  moves : List (O.Turn Raw) → ℕ
  moves [] = zero
  moves (O.turn _ _ _ (O.advance _) ∷ ts) = moves ts
  moves (O.turn _ _ _ (O.delegate _) ∷ ts) = suc (moves ts)

  same-holder : ∀ {h k ts} → A.History h ts k → moves ts ≡ zero → O.owner h ≡ O.owner k
  same-holder A.stop _ = refl
  same-holder (A.more (A.accept _ _ _) rest) none = same-holder rest none
  same-holder (A.more (A.give _) rest) none = absurd (snotz none)

  module AtHead (h : Head) (worker : ℕ) where
    private
      same = discreteℕ (O.owner h) worker

      arrive : Dec (O.owner h ≡ worker) → Head
      arrive (yes _) = h
      arrive (no _) = O.head worker (suc (O.epoch h)) (O.state h)

      permit : Dec (O.owner h ≡ worker) → Type d
      permit (yes _) = Unit*
      permit (no _) = Grant h worker

      cost : Dec (O.owner h ≡ worker) → ℕ
      cost (yes _) = zero
      cost (no _) = suc zero

    acquired = arrive same
    Consent = permit same

    -- A branch can propose a concrete wire event and a typed residual
    -- at the acquisition head without claiming the sole live turn.
    EventAt : Head → Type (ℓ-max ℓ r)
    EventAt k = Σ[ u ∈ Raw ] Σ[ k′ ∈ Head ]
      A.Step k (O.turn key (O.owner k) (O.epoch k) (O.advance u)) k′
    Event = EventAt acquired

    actual-owner : O.owner acquired ≡ worker
    actual-owner with same
    ... | yes p = p
    ... | no _ = refl

    owns-already : O.owner h ≡ worker → Consent
    owns-already p with same
    ... | yes _ = tt*
    ... | no neq = absurd (neq p)

    needs-grant : (O.owner h ≡ worker → ⊥) → Consent ≃ Grant h worker
    needs-grant neq with same
    ... | yes p = absurd (neq p)
    ... | no _ = isoToEquiv (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl))

    private
      schedule′ : (w : Dec (O.owner h ≡ worker)) → EventAt (arrive w) → List (O.Turn Raw)
      schedule′ (yes _) (u , _) =
        O.turn key (O.owner h) (O.epoch h) (O.advance u) ∷ []
      schedule′ (no _) (u , _) =
        O.turn key (O.owner h) (O.epoch h) (O.delegate worker) ∷
        O.turn key worker (suc (O.epoch h)) (O.advance u) ∷ []

      admit : (w : Dec (O.owner h ≡ worker)) (c : permit w) (e : EventAt (arrive w)) →
        A.History h (schedule′ w e) (fst (snd e))
      admit (yes _) _ (_ , _ , take) = A.more take A.stop
      admit (no _) donor (_ , _ , take) =
        A.more (A.give (snd (snd (snd (A.gate take))))) (A.more take A.stop)

    schedule = schedule′ same
    commit : Consent → (e : Event) → A.History h (schedule e) (fst (snd e))
    commit = admit same

    -- Lower bound among *all* accepted histories to that worker. The
    -- schedule above meets it, conditional on consent and a decoded event.
    transfer-necessary : ∀ {k ts} → (O.owner h ≡ worker → ⊥) →
      A.History h ts k → O.owner k ≡ worker → moves ts ≡ zero → ⊥
    transfer-necessary different hist at-worker none = different (same-holder hist none ∙ at-worker)

    transfer-cost : (e : Event) → moves (schedule e) ≡ cost same
    transfer-cost e with same
    ... | yes _ = refl
    ... | no _ = refl

    -- A concrete fork contract for a saved interactive continuation. The
    -- offered interface may have moved. After carrying the old input
    -- along its chosen interface path, compare it with the very input
    -- decoded by the origin, then compare the two live residuals.
    module Archived (old : M.Frame) (a : M.Input old) where
      current = O.state acquired
      accepted : (e : Event) → M.Input current
      accepted (_ , _ , s) = fst (A.dispatch s)

      Matches : Event → Type ℓ
      Matches e = Σ[ p ∈ M.announce old ≡ M.announce current ]
        (M.Graft.carry old current p a ≡ accepted e) × M.Graft.Preserves old current p a

      saved = M.expose (M.following old a)
      actual : Event → M.Future
      actual (_ , k , _) = M.expose (O.state k)

      resumes : (e : Event) → Matches e → saved ≡ actual e
      resumes e@(_ , _ , take) (p , same-input , residual) =
        (λ i → M.Graft.destination old current p a i , residual i)
        ∙ cong M.expose (cong (M.following current) same-input ∙ snd (snd (A.dispatch take)))

      -- The restored suffix has the same complete resulting world and
      -- live behavior, for every finite prefix of the archived resident.
      graft : (e : Event) → Matches e → (tail : M.Cut.Prefix (snd saved)) →
        Σ[ next ∈ M.Cut.Prefix (snd (actual e)) ]
          Path M.Future (M.Cut.cut tail , M.Cut.resume tail)
                        (M.Cut.cut next , M.Cut.resume next)
      graft e ok tail = J (λ (f : M.Future) _ → Σ[ next ∈ M.Cut.Prefix (snd f) ]
         Path M.Future (M.Cut.cut tail , M.Cut.resume tail)
                       (M.Cut.cut next , M.Cut.resume next)) (tail , refl) (resumes e ok)

    -- Branch obligations can depend on the wire event, the resulting
    -- register and the proof of the decoded answer. One successful
    -- handoff authorizes a common act for any number of fork observers.
    module Forks {a i b} (L : Event → Type a) (I : Type i) (R : I → Event → Type b) where
      module F = Reconcile Event Consent L I R
      open F public using (Joined; Branches; Residual; restrict; exact)

      enacted : (j : Joined) →
        A.History h (schedule (fst (fst j))) (fst (snd (fst (fst j))))
      enacted (anchor , permit , _) = commit permit (fst anchor)

    module SavedForks {i} (I : Type i) (anchor : M.Frame) (first : M.Input anchor)
                      (fork : I → M.Frame) (input : (i : I) → M.Input (fork i)) where
      module Side (i : I) = Archived (fork i) (input i)
      module Family = Forks (Archived.Matches anchor first) I Side.Matches

      -- Each sibling is entitled to inspect its own saved suffix at the
      -- one resulting live machine. Running these previews consumes no
      -- further authority on that machine.
      graft-every : (j : Family.Joined) (i : I)
        (tail : M.Cut.Prefix (snd (Side.saved i))) →
        Σ[ next ∈ M.Cut.Prefix (snd (Side.actual i (fst (fst j)))) ]
          Path M.Future (M.Cut.cut tail , M.Cut.resume tail)
                        (M.Cut.cut next , M.Cut.resume next)
      graft-every ((e , _) , _ , witnesses) i = Side.graft i e (witnesses i)
