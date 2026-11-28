{-# OPTIONS --cubical --safe --guardedness #-}
module OpenImageFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; _∙ₑ_)
open import Cubical.Foundations.HLevels using (isContrΣ)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
open import OpenImageSyntax
import OpenImageMachine

-- Capturing before the end of a cyclic program requires only the chosen
-- prefix depth. The remaining program will be observed at a separately
-- chosen horizon after the handoff.
module Image (facts : Tape → ℕ → Maybe Reply) (grant : Tape → ℕ → Bool) (code : Code) where
  module M = OpenImageMachine.At facts grant
  module R = M.Running code
  module P = M.P
  module E = M.E
  open M using (step; at; move)
  open R using (expand)

  -- Stored state has no continuation closure. PC and the chronological
  -- addressed clock tape suffice to reconstruct it from its own code.
  Snapshot = Tape × ℕ

  checkpoint : ℕ → ℕ → Tape → Snapshot
  checkpoint zero pc t = t , pc
  checkpoint (suc n) pc t with step code pc t
  ... | at out = t , pc
  ... | move q arms def a = checkpoint n (dispatch (fst (fst a)) arms def) (recordEvent t q (fst a))

  Prefix : ℕ → ℕ → ℕ → Tape → Type
  Prefix n m pc t = E.C.Trace n (expand (n + m) pc t)

  -- Replay uses the actual answer of the interpreted run, rather than
  -- the canonical row that the executable table lookup would choose.
  archive : (n m pc : ℕ) (t : Tape) → Prefix n m pc t → Snapshot
  archive zero m pc t u = t , pc
  archive (suc n) m pc t u with step code pc t
  ... | at out = t , pc
  ... | move q arms def a =
    let v , rest = u in archive n m (dispatch (fst (fst v)) arms def) (recordEvent t q (fst v)) rest

  constrained : (n m pc : ℕ) (t : Tape) → isContr (Prefix n m pc t)
  constrained zero m pc t = tt* , λ _ → refl
  constrained (suc n) m pc t with step code pc t
  ... | at out = tt* , λ _ → refl
  ... | move q arms def a = isContrΣ (a , M.same-answer {_} {q} a)
    (λ v → constrained n m (dispatch (fst (fst v)) arms def) (recordEvent t q (fst v)))

  follows : (n m pc : ℕ) (t : Tape) (r : Prefix n m pc t) →
            archive n m pc t r ≡ checkpoint n pc t
  follows zero m pc t r = refl
  follows (suc n) m pc t r with step code pc t
  ... | at out = refl
  ... | move q arms def a =
    follows n m (dispatch (fst (fst v)) arms def) (recordEvent t q (fst v)) (snd r)
    ∙ cong (λ z → checkpoint n (dispatch (fst (fst z)) arms def) (recordEvent t q (fst z)))
            (M.same-answer {_} {q} v a)
    where v = fst r

  -- Equality includes every query, returned value and clock bit, as well
  -- as the destination program counter. This is an equivalence of the
  -- actual prefix fibers over a proposed loadable archive.
  reachable : (n m pc : ℕ) (t : Tape) (s : Snapshot) →
    fiber (archive n m pc t) s ≃ (checkpoint n pc t ≡ s)
  reachable n m pc t s = Σ-contractFst ctr ∙ₑ pathToEquiv (cong (_≡ s) (follows n m pc t (fst ctr)))
    where ctr = constrained n m pc t

  -- The world of the interpreted prefix is the tape in its reconstructed
  -- machine state. Thus editing can run at that very cut.
  site : (n m pc : ℕ) (t : Tape) (r : Prefix n m pc t) →
    fst (E.C.after n (expand (n + m) pc t) r) ≡ fst (archive n m pc t r)
  site zero m pc t r = refl
  site (suc n) m pc t r with step code pc t
  ... | at out = refl
  ... | move q arms def a =
    let v , rest = r in site n m (dispatch (fst (fst v)) arms def) (recordEvent t q (fst v)) rest

  private
    form : (n pc : ℕ) (t : Tape) → M.Turn t → P.Program M.returns t
    form n pc t (at z) = P.ret z
    form zero pc t (move q arms def a) = P.ret (OpenImageMachine.yielded pc)
    form (suc n) pc t (move q arms def a) = P.call q
      (λ u → expand n (dispatch (fst (fst u)) arms def) (recordEvent t q (fst u)))

    unfold : (n pc : ℕ) (t : Tape) → expand n pc t ≡ form n pc t (step code pc t)
    unfold zero pc t with step code pc t
    ... | at z = refl
    ... | move q arms def a = refl
    unfold (suc n) pc t with step code pc t
    ... | at z = refl
    ... | move q arms def a = refl

    record Shown {A : Type} {B : A → Type} (f : (x : A) → B x) (x : A) (y : B x) : Type where
      constructor evidence
      field path : f x ≡ y
    inspect : {A : Type} {B : A → Type} (f : (x : A) → B x) (x : A) → Shown f x (f x)
    inspect f x = evidence refl

  -- The saved PC regenerates exactly the unconsumed program, including
  -- its branching on subsequent replies. This holds for every choice of
  -- future horizon independently of how deep the captured prefix was.
  remainder : (n m pc : ℕ) (t : Tape) (r : Prefix n m pc t) →
    E.C.after n (expand (n + m) pc t) r ≡
    let w , addr = archive n m pc t r in (w , expand m addr w)
  remainder zero m pc t r = refl
  remainder (suc n) m pc t r with step code pc t | inspect (step code pc) t
  ... | at z | evidence h =
    λ i → t , (sym (unfold m pc t ∙ cong (form m pc t) h)) i
  ... | move q arms def a | _ = let v , rest = r in
    remainder n m (dispatch (fst (fst v)) arms def) (recordEvent t q (fst v)) rest

  -- A user of the captured image may be given its full code and PC or
  -- a restricted capability depending on the reached tape. In either
  -- case the editor may ignore the old residual and run arbitrary effects.
  module Saved (n m pc : ℕ) (t : Tape) {e} (Cap : Tape → Type e)
               (showAt : (w : Tape) → Code → ℕ → Cap w) where
    module V = E.Seen Cap
    archived : V.Instrument M.returns
    V.Instrument.start archived = t
    V.Instrument.body archived = expand (n + m) pc t
    V.Instrument.depth archived = n
    V.Instrument.expose archived u =
      showAt (fst (E.C.after n (expand (n + m) pc t) u)) code (snd (archive n m pc t u))
    module D = V.Instrument archived

    exposed : Snapshot → V.Frame
    exposed (w , addr) = w , showAt w code addr

    reads-archive : (u : D.Histories) → D.frame u ≡ exposed (checkpoint n pc t)
    reads-archive u = cong exposed ((λ i → site n m pc t u i , snd (archive n m pc t u))
                                    ∙ follows n m pc t u)

    origins : (visible : V.Frame) → D.Origins visible ≃ (exposed (checkpoint n pc t) ≡ visible)
    origins visible = Σ-contractFst ctr ∙ₑ pathToEquiv (cong (_≡ visible) (reads-archive (fst ctr)))
      where ctr = constrained n m pc t

    -- Eliminate the higher-level prefix entirely: even a client that aborts
    -- the old operation or replaces it with open code acts on the concrete
    -- stored tape and its exported capability. The result test is dependent.
    real = exposed (checkpoint n pc t)

    edit-adequate : ∀ {b q} {B : Tape → Type b} (k : (w : Tape) → Cap w → P.Program B w)
      (Q : Σ Tape B → Type q) → E.C.Obs (D.intervene k) Q ≃
      E.C.Obs (k (fst real) (snd real)) Q
    edit-adequate k Q = E.edit-runs n (expand (n + m) pc t) (λ u → action (D.frame u)) Q
      ∙ₑ Σ-contractFst ctr ∙ₑ pathToEquiv (cong (λ F → E.C.Obs (action F) Q) (reads-archive (fst ctr)))
      where
      ctr = constrained n m pc t
      action : (f : V.Frame) → _
      action (w , cap) = k w cap

  -- Install another numeric image at the captured cursor. This gives
  -- both directions between an effectful EditedFrontier client's proof
  -- and a proof about the ordinary first-order driver at the saved state.
  module Install (n m pc : ℕ) (t : Tape) (replacement : Code) (future : ℕ) where
    module D = Saved n m pc t (λ _ → ℕ) (λ _ _ addr → addr)
    module New = M.Running replacement
    snap = checkpoint n pc t
    client : (w : Tape) → ℕ → P.Program M.returns w
    client w addr = New.expand future addr w
    edits = D.D.intervene client

    replacement-exact : ∀ {q} (Q : Tape × OpenImageMachine.Outcome → Type q) →
      E.C.Obs edits Q ≃ Q (New.drive future (snd snap) (fst snap))
    replacement-exact Q =
      D.edit-adequate client Q ∙ₑ Σ-contractFst ctr
      ∙ₑ pathToEquiv (cong Q (New.faithful future (snd snap) (fst snap) (fst ctr)))
      where ctr = New.unique future (snd snap) (fst snap)
