{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionOwnedTurn where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; znots; injSuc)
open import Cubical.Data.Empty.Base using (⊥) renaming (rec to absurd)
import ResidentProtocol as RP
import InteractionMachine as M
import InteractionCompilation as C
import InteractionArchive
import InteractionSocket
open C.ProcessCode renaming (advance to step-reg)
open RP.Signature

record Head {ℓ} (F : Type ℓ) : Type ℓ where
  constructor head
  field
    owner epoch : ℕ
    state : F
open Head public

data Intent {r} (Raw : Type r) : Type r where
  delegate : ℕ → Intent Raw
  advance : Raw → Intent Raw

record Turn {r} (Raw : Type r) : Type r where
  constructor turn
  field
    endpoint actor expected : ℕ
    intent : Intent Raw
open Turn public

module Session {ℓ} {S : RP.Signature ℓ ℓ ℓ} (P : C.ProcessCode S) where
  module Cut = M.Cuts {S = S}

  Frame = Σ (World S) (Reg P)
  Published = Σ (World S) (Command S)
  Future = Σ (World S) (M.Live S)

  announce : Frame → Published
  announce (s , c) = s , output P c

  Reply : Published → Type ℓ
  Reply (s , o) = Answer S s o

  Input : Frame → Type ℓ
  Input x = Reply (announce x)

  following : (x : Frame) → Input x → Frame
  following (s , c) a = next S s (output P c) a , step-reg P c a

  expose : Frame → Future
  expose (s , c) = s , run P c

  -- Reopen the register at the actual end of a typed interaction prefix.
  at-cut : (x : Frame) (h : Cut.Prefix (snd (expose x))) → Reg P (Cut.cut h)
  at-cut (s , c) Cut.here = c
  at-cut x (Cut.event a h) = at-cut (following x a) h

  at-residual : (x : Frame) (h : Cut.Prefix (snd (expose x))) →
    run P (at-cut x h) ≡ Cut.resume h
  at-residual x Cut.here = refl
  at-residual x (Cut.event a h) = at-residual (following x a) h

  -- Reuse an actual answer on a branch with an identified dependent
  -- offer. Its destination world moves with the offer and that answer.
  -- The receiving branch executes its own continuation.
  module Graft (old new : Frame) (seam : announce old ≡ announce new) where
    carry : Input old → Input new
    carry = subst Reply seam

    after : Input old → Frame
    after a = following new (carry a)

    destination : (a : Input old) → fst (following old a) ≡ fst (after a)
    destination a i = next S (fst (seam i)) (snd (seam i)) (subst-filler Reply seam a i)

    Preserves : (a : Input old) → Type ℓ
    Preserves a = PathP (λ i → M.Live S (destination a i))
                       (snd (expose (following old a))) (snd (expose (after a)))

    -- A future prefix is safe to graft when the residual identified by
    -- the two replies is the one the branch really runs.
    carry-prefix : (a : Input old) → Preserves a →
      (h : Cut.Prefix (snd (expose (following old a)))) →
      Σ[ k ∈ Cut.Prefix (snd (expose (after a))) ]
        Path Future (Cut.cut h , Cut.resume h) (Cut.cut k , Cut.resume k)
    carry-prefix a same = J
      (λ (y : Future) _ → (h : Cut.Prefix (snd (expose (following old a)))) →
        Σ[ k ∈ Cut.Prefix (snd y) ] Path Future (Cut.cut h , Cut.resume h) (Cut.cut k , Cut.resume k))
      (λ h → h , refl) (λ i → destination a i , same i)

  -- Projection of an accepted ec_step history at one endpoint. The turn
  -- carries the wire payload. Its admission witness also recovers the
  -- particular typed answer fed to the resident. A successful last
  -- advance can leave a terminal head; another step requires liveness.
  module Accepted {r} (key : ℕ) (Raw : Type r) (live : Frame → Bool)
                  (decode : (x : Frame) → Raw → Maybe (Input x)) where
    δ : Frame → Raw → Maybe Frame
    δ x u = map-Maybe (following x) (decode x u)

    data Step : Head Frame → Turn Raw → Head Frame → Type (ℓ-max ℓ r) where
      give : ∀ {who e x dst} → live x ≡ true →
        Step (head who e x) (turn key who e (delegate dst)) (head dst (suc e) x)
      accept : ∀ {who e x u} → live x ≡ true → (a : Input x) → decode x u ≡ just a →
        Step (head who e x) (turn key who e (advance u)) (head who (suc e) (following x a))

    gate : ∀ {h t k} → Step h t k →
      (endpoint t ≡ key) × (actor t ≡ owner h) × (expected t ≡ epoch h) × (live (state h) ≡ true)
    gate (give l) = refl , refl , refl , l
    gate (accept l a d) = refl , refl , refl , l

    tick : ∀ {h t k} → Step h t k → epoch k ≡ suc (epoch h)
    tick (give l) = refl
    tick (accept l a d) = refl

    Dispatch : Intent Raw → Frame → Frame → Type ℓ
    Dispatch (delegate dst) x y = x ≡ y
    Dispatch (advance u) x y =
      Σ[ a ∈ Input x ] (decode x u ≡ just a) × (following x a ≡ y)

    dispatch : ∀ {h t k} → Step h t k → Dispatch (intent t) (state h) (state k)
    dispatch (give l) = refl
    dispatch (accept l a d) = a , d , refl

    move-result : ∀ {h k src who e u} → Step h (turn src who e (advance u)) k →
      δ (state h) u ≡ just (state k)
    move-result {h} s =
      cong (map-Maybe (following (state h))) (fst (snd (dispatch s))) ∙ cong just (snd (snd (dispatch s)))

    -- Recover the typed dispatch witness from the optional state
    -- transition used by the first-order ledger, including its exact
    -- destination register. The decoder may reject a wire payload.
    from-δ : ∀ {who e x u y} → live x ≡ true → δ x u ≡ just y →
      Step (head who e x) (turn key who e (advance u)) (head who (suc e) y)
    from-δ {who} {e} {x} {u} {y} l = inspect (decode x u) refl
      where
      inspect : (m : Maybe (Input x)) → decode x u ≡ m →
        map-Maybe (following x) m ≡ just y →
        Step (head who e x) (turn key who e (advance u)) (head who (suc e) y)
      inspect nothing d p = absurd (¬nothing≡just p)
      inspect (just a) d p =
        subst (λ z → Step (head who e x) (turn key who e (advance u)) (head who (suc e) z))
          (just-inj _ _ p) (accept l a d)

    -- The successful turn exists precisely when this live resident
    -- decodes the presented wire input. A remote peer supplies the raw
    -- message; protocol inhabitation or scheduler fairness is not assumed.
    progress : ∀ {h u} → live (state h) ≡ true →
      (Σ[ a ∈ Input (state h) ] decode (state h) u ≡ just a) →
      Σ[ k ∈ Head Frame ] Step h (turn key (owner h) (epoch h) (advance u)) k
    progress {head who e x} l (a , d) = _ , accept l a d

    answered : ∀ {h k src who e u} → Step h (turn src who e (advance u)) k →
      Σ[ a ∈ Input (state h) ] decode (state h) u ≡ just a
    answered s = fst (dispatch s) , fst (snd (dispatch s))

    -- These are the occupied endpoint clauses of HOL ec_step_exact.
    -- Existence of its optional result suffices to recover a typed Step;
    -- the cubical proof of recovery retains the actual decoded answer.
    result : Head Frame → Intent Raw → Maybe (Head Frame)
    result (head who e x) (delegate dst) = just (head dst (suc e) x)
    result (head who e x) (advance u) = map-Maybe (head who (suc e)) (δ x u)

    Checks : Head Frame → Turn Raw → Head Frame → Type ℓ
    Checks h t k = (endpoint t ≡ key) × (actor t ≡ owner h) × (expected t ≡ epoch h) ×
                   (live (state h) ≡ true) × (result h (intent t) ≡ just k)

    erase : ∀ {h t k} → Step h t k → Checks h t k
    erase (give l) = refl , refl , refl , l , refl
    erase (accept {who} {e} {x} l a d) = refl , refl , refl , l ,
      cong (λ m → map-Maybe (head who (suc e)) (map-Maybe (following x) m)) d

    admit : ∀ {h t k} → Checks h t k → Step h t k
    admit {h = h@(head who e x)} {t} {k} (pk , pw , pe , l , effect) =
      subst (λ msg → Step h msg k) (λ i → turn (pk (~ i)) (pw (~ i)) (pe (~ i)) (intent t))
        (local (intent t) effect)
      where
      local : (op : Intent Raw) → result h op ≡ just k → Step h (turn key who e op) k
      local (delegate dst) ok = subst (Step h (turn key who e (delegate dst)))
        (just-inj _ _ ok) (give l)
      local (advance u) ok = select (δ x u) refl ok
        where
        select : (m : Maybe Frame) → δ x u ≡ m → map-Maybe (head who (suc e)) m ≡ just k →
          Step h (turn key who e (advance u)) k
        select nothing d p = absurd (¬nothing≡just p)
        select (just y) d p = subst (Step h (turn key who e (advance u)))
          (just-inj _ _ p) (from-δ l d)

    private
      off-by-one : ∀ n → n ≡ suc n → ⊥
      off-by-one zero p = znots p
      off-by-one (suc n) p = off-by-one n (injSuc p)

    -- Even same-owner delegation invalidates the old stamp on this
    -- serial head. Distinct speculative copies can each take that step.
    spent : ∀ {h t k z} → Step h t k → Step k t z → ⊥
    spent {h = h} use again = off-by-one (epoch h)
      (sym (fst (snd (snd (gate use)))) ∙ fst (snd (snd (gate again))) ∙ tick use)

    data History : Head Frame → List (Turn Raw) → Head Frame → Type (ℓ-max ℓ r) where
      stop : ∀ {h} → History h [] h
      more : ∀ {h k z t ts} → Step h t k → History k ts z → History h (t ∷ ts) z

    join : ∀ {h m z ts us} → History h ts m → History m us z → History h (ts ++ us) z
    join stop u = u
    join (more s t) u = more s (join t u)

    count : ∀ {h ts k} → History h ts k → epoch k ≡ length ts + epoch h
    count stop = refl
    count (more {h} {k} {t = t} {ts} s rest) =
      count rest ∙ cong (length ts +_) (tick s) ∙ +-suc (length ts) (epoch h)

    prefix : ∀ {h ts k} → History h ts k → Cut.Prefix (snd (expose (state h)))
    prefix stop = Cut.here
    prefix (more (give l) rest) = prefix rest
    prefix (more (accept l a d) rest) = Cut.event a (prefix rest)

    end-state : ∀ {h ts k} (trace : History h ts k) →
      (Cut.cut (prefix trace) , at-cut (state h) (prefix trace)) ≡ state k
    end-state stop = refl
    end-state (more (give l) rest) = end-state rest
    end-state (more (accept l a d) rest) = end-state rest

    future : ∀ {h ts k} (trace : History h ts k) →
      Path Future (Cut.cut (prefix trace) , Cut.resume (prefix trace)) (expose (state k))
    future stop = refl
    future (more (give l) rest) = future rest
    future (more (accept l a d) rest) = future rest

    Audit : Head Frame → List (Turn Raw) → Head Frame → Type ℓ
    Audit h [] z = h ≡ z
    Audit h (t ∷ ts) z = Σ[ k ∈ Head Frame ] Checks h t k × Audit k ts z

    record-checks : ∀ {h ts k} → History h ts k → Audit h ts k
    record-checks stop = refl
    record-checks (more {k = mid} s rest) = mid , erase s , record-checks rest

    -- Comparing two accepted replays requires the whole starting head.
    -- The equality includes its register. Different proofs of decoding
    -- have no effect on this final head.
    same-head : ∀ {h ts k z} → Audit h ts k → Audit h ts z → k ≡ z
    same-head {ts = []} p q = sym p ∙ q
    same-head {ts = t ∷ ts} {k} (a , step₁ , tail₁) (b , step₂ , tail₂) =
      same-head {ts = ts} (subst (λ v → Audit v ts k) intermediate tail₁) tail₂
      where
      intermediate : a ≡ b
      intermediate = just-inj a b
        (sym (snd (snd (snd (snd step₁)))) ∙ snd (snd (snd (snd step₂))))

    replay : ∀ {h ts z} → Audit h ts z → History h ts z
    replay {h} {[]} p = subst (History h []) p stop
    replay {h} {t ∷ ts} (k , ok , rest) = more (admit ok) (replay {k} {ts} rest)

    after-audit : ∀ {h ts k} → Audit h ts k →
      Σ[ p ∈ Cut.Prefix (snd (expose (state h))) ]
        Path Future (Cut.cut p , Cut.resume p) (expose (state k))
    after-audit {h} {ts} {k} trail = prefix history , future history
      where history = replay {h} {ts} {k} trail

-- Two archived routing registers show the same button. The same new
-- owner receives the same unit input with the right epoch on each fork.
-- Their actual resident continuations display different results.
module Button where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Bool using (not; false≢true)
  private module B = InteractionSocket.Button
  private module A = InteractionArchive.ButtonArchive

  code : C.ProcessCode B.button
  Reg code = A.State
  output code = A.label
  C.ProcessCode.advance code = A.step

  module R = Session code
  module Owner = R.Accepted 8 Unit (λ _ → true) (λ _ _ → just tt)

  boot : Bool → R.Frame
  boot b = tt , false , b

  first = turn 8 10 0 (delegate {Raw = Unit} 20)
  click = turn 8 20 1 (advance tt)

  trace : (b : Bool) → Owner.History (head 10 0 (boot b)) (first ∷ click ∷ [])
                                     (head 20 2 (tt , b , not b))
  trace b = Owner.more (Owner.give refl) (Owner.more (Owner.accept refl tt refl) Owner.stop)

  same-offer : R.announce (boot false) ≡ R.announce (boot true)
  same-offer = refl

  module Branch = R.Graft (boot false) (boot true) same-offer

  -- Even knowing the successor world and every turn header leaves the
  -- pending wire's next routing choice unconstrained.
  incompatible : Branch.Preserves tt → ⊥
  incompatible h = false≢true (cong M.offer h)
