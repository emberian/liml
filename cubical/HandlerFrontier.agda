{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerFrontier where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import ResidentHandler

-- Group executions by what they expose at a boundary, retaining the path
-- to the chosen observation even when the environment has higher paths.
partitionBy : ∀ {d x q} {D : Type d} {X : Type x} (f : D → X) (Q : X → Type q) →
  (Σ[ t ∈ D ] Q (f t)) ≃ (Σ[ v ∈ X ] (fiber f v × Q v))
partitionBy f Q = isoToEquiv (iso enc dec sec inv)
  where
  enc : _ → _
  enc (t , z) = f t , (t , refl) , z
  dec : _ → _
  dec (v , (t , h) , z) = t , subst Q (sym h) z
  sec : (u : _) → enc (dec u) ≡ u
  sec (v , (t , h) , z) i = h i , (t , λ j → h (i ∧ j)) , subst-filler Q (sym h) z (~ i)
  inv : (u : _) → dec (enc u) ≡ u
  inv (t , z) i = t , substRefl {B = Q} z i

module Checkpoints {w c r : Level} (T : RP.Signature w c r) where
  module P = RP.Protocol T
  open P using (World; Program; ret; call; Play; end; value; bind)

  readAt : ∀ {a x} {A : World → Type a} (p : Program A x) → Play p → Σ World A
  readAt p u = end p u , value p u

  Obs : ∀ {a x q} {A : World → Type a} → Program A x → (Σ World A → Type q) → Type _
  Obs p Q = Σ[ u ∈ Play p ] Q (readAt p u)

  -- A capture observes at most n replies of this particular operation.
  -- If it returns early, the outer waiting program is still unobserved.
  Trace : ∀ {a x} {A : World → Type a} → ℕ → Program A x → Type r
  Trace zero p = Unit*
  Trace (suc n) (ret v) = Unit*
  Trace (suc n) (call o f) = Σ[ v ∈ P.Answer _ o ] Trace n (f v)

  after : ∀ {a x} {A : World → Type a} (n : ℕ) (p : Program A x)
        → Trace n p → Σ World (Program A)
  after {x = x} zero p _ = x , p
  after {x = x} (suc n) (ret v) _ = x , ret v
  after (suc n) (call o f) (v , pre) = after n (f v) pre

  -- Sampling twice produces the same operation prefix as a single capture.
  -- The second sample starts in the world and residual reached by the first.
  refine : ∀ {a x} {A : World → Type a} (n m : ℕ) (p : Program A x)
         → Trace (n + m) p ≃ (Σ[ s ∈ Trace n p ] Trace m (snd (after n p s)))
  refine zero m p = isoToEquiv (iso (tt* ,_) snd (λ _ → refl) (λ _ → refl))
  refine (suc n) zero (ret v) = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
  refine (suc n) (suc m) (ret v) = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*)
                                              (λ _ → refl) (λ _ → refl))
  refine (suc n) m (call o f) = isoToEquiv (iso split join split-join join-split)
    where
    split : _ → _
    split (v , both) = let s , t = fst (refine n m (f v)) both in (v , s) , t
    join : _ → _
    join ((v , s) , t) = v , fst (invEquiv (refine n m (f v))) (s , t)
    split-join : (st : _) → split (join st) ≡ st
    split-join ((v , s) , t) i =
      let b , h = secEq (refine n m (f v)) (s , t) i in (v , b) , h
      where open import Cubical.Foundations.Equiv using (secEq)
    join-split : (both : _) → join (split both) ≡ both
    join-split (v , both) i = v , retEq (refine n m (f v)) both i
      where open import Cubical.Foundations.Equiv using (retEq)

  module Pending {a b} {A : World → Type a} {B : World → Type b}
                 (k : (y : World) → A y → Program B y) where
    resume : ∀ {x} (n : ℕ) (p : Program A x) (s : Trace n p)
           → Program B (fst (after n p s))
    resume n p s = bind (snd (after n p s)) k

    Pieces : ∀ {x} → ℕ → Program A x → Type r
    Pieces n p = Σ[ s ∈ Trace n p ] Play (resume n p s)

    suspend : ∀ {x} (n : ℕ) (p : Program A x) → Play (bind p k) → Pieces n p
    suspend zero p u = tt* , u
    suspend (suc n) (ret v) u = tt* , u
    suspend (suc n) (call o f) (v , u) =
      let s , t = suspend n (f v) u in (v , s) , t

    replay : ∀ {x} (n : ℕ) (p : Program A x) → Pieces n p → Play (bind p k)
    replay zero p (_ , t) = t
    replay (suc n) (ret v) (_ , t) = t
    replay (suc n) (call o f) ((v , s) , t) = v , replay n (f v) (s , t)

    private
      replay-suspend : ∀ {x} (n : ℕ) (p : Program A x) (u : Play (bind p k))
                     → replay n p (suspend n p u) ≡ u
      replay-suspend zero p u = refl
      replay-suspend (suc n) (ret z) u = refl
      replay-suspend (suc n) (call o f) (v , u) i = v , replay-suspend n (f v) u i

      suspend-replay : ∀ {x} (n : ℕ) (p : Program A x) (u : Pieces n p)
                     → suspend n p (replay n p u) ≡ u
      suspend-replay zero p u = refl
      suspend-replay (suc n) (ret z) u = refl
      suspend-replay (suc n) (call o f) ((v , s) , t) i =
        let b , h = suspend-replay n (f v) (s , t) i in (v , b) , h

    decompose : ∀ {x} (n : ℕ) (p : Program A x) → Play (bind p k) ≃ Pieces n p
    decompose n p = isoToEquiv (iso (suspend n p) (replay n p) (suspend-replay n p) (replay-suspend n p))

    inspect : ∀ {x} (n : ℕ) (p : Program A x) → Play (bind p k) → Trace n p
    inspect n p u = fst (suspend n p u)

    -- Agreement with s includes the path identifying the recorded replies.
    completions : ∀ {x} (n : ℕ) (p : Program A x) (s : Trace n p)
                → fiber (inspect n p) s ≃ Play (resume n p s)
    completions n p s =
      Σ-cong-equiv-fst {B = λ u → fst u ≡ s} (decompose n p)
      ∙ₑ invEquiv (fiberProjEquiv (Trace n p) (λ u → Play (resume n p u)) s)

    read : ∀ {x} (q : Program B x) → Play q → Σ World B
    read = readAt

    replay-result : ∀ {x} (n : ℕ) (p : Program A x) (s : Trace n p)
                  (u : Play (resume n p s))
                  → read (bind p k) (replay n p (s , u)) ≡ read (resume n p s) u
    replay-result zero p s u = refl
    replay-result (suc n) (ret z) s u = refl
    replay-result (suc n) (call o f) (v , s) u = replay-result n (f v) s u

    -- Recording a prefix also commutes with carrying an arbitrary
    -- proof about the final typed result, including its final cut.
    observations : ∀ {x q} (n : ℕ) (p : Program A x) (Q : Σ World B → Type q) →
      Obs (bind p k) Q ≃ (Σ[ s ∈ Trace n p ] Obs (resume n p s) Q)
    observations n p Q =
      Σ-cong-equiv (decompose n p) (λ u → pathToEquiv (cong Q (same-result u)))
      ∙ₑ isoToEquiv (iso (λ { ((s , t) , z) → s , t , z })
                        (λ { (s , t , z) → (s , t) , z }) (λ _ → refl) (λ _ → refl))
      where
      same-result : (u : Play (bind p k)) → readAt (bind p k) u ≡
        let s , t = suspend n p u in readAt (resume n p s) t
      same-result u = sym (cong (read (bind p k)) (replay-suspend n p u)) ∙
                      replay-result n p (fst (suspend n p u)) (snd (suspend n p u))

    observed-completions : ∀ {x q} (n : ℕ) (p : Program A x) (s : Trace n p)
      (Q : Σ World B → Type q) →
      fiber (λ (u : Obs (bind p k) Q) → inspect n p (fst u)) s ≃ Obs (resume n p s) Q
    observed-completions n p s Q =
      Σ-cong-equiv-fst {B = λ u → fst u ≡ s} (observations n p Q)
      ∙ₑ invEquiv (fiberProjEquiv (Trace n p) (λ u → Obs (resume n p u) Q) s)

    -- The second capture is taken inside the same handler. Reaching its
    -- return does not spend unused budget on k.
    capture-twice : ∀ {x} (n m : ℕ) (p : Program A x) (u : Play (bind p k)) →
      fst (refine n m p) (inspect (n + m) p u) ≡
      let s , t = suspend n p u in s , inspect m (snd (after n p s)) t
    capture-twice zero m p u = refl
    capture-twice (suc n) zero (ret z) u = refl
    capture-twice (suc n) (suc m) (ret z) u = refl
    capture-twice (suc n) m (call o f) (v , u) i =
      let s , t = capture-twice n m (f v) u i in (v , s) , t

  module Subsequent {a b q} {A : World → Type a} {B : World → Type b}
                    (k : (y : World) → A y → Program B y) (Q : Σ World B → Type q) where
    later : Σ World A → Type _
    later (y , v) = Obs (k y v) Q

    private
      last-value : ∀ {x} (p : Program A x) (v : P.TwoPlays k p) →
        readAt (bind p k) (P.glue-play k p v) ≡ readAt (k (end p (fst v)) (value p (fst v))) (snd v)
      last-value (ret z) (tt* , t) = refl
      last-value (call o f) ((v , s) , t) = last-value (f v) (s , t)

    -- Independent of capture; running a test after the waiting context
    -- can itself be used as an evidence-valued test on the handoff.
    pasting : ∀ {x} (p : Program A x) → Obs p later ≃ Obs (bind p k) Q
    pasting p = isoToEquiv (iso (λ { (r , t , z) → (r , t) , z })
                                (λ { ((r , t) , z) → r , t , z }) (λ _ → refl) (λ _ → refl))
      ∙ₑ Σ-cong-equiv (invEquiv (P.sequence-equiv k p))
           (λ s → pathToEquiv (cong Q (sym (last-value p s))))

  -- A changed implementation may arrive at this cut via a different
  -- residual operation. A completion test receives the exact world and
  -- response at the handoff, and can demand evidence depending on both.
  module Boundary {a} (A : World → Type a) where
    Handoff = Σ World A

    outcome : ∀ {x} (p : Program A x) → Play p → Handoff
    outcome p u = end p u , value p u

    Over : ∀ {x} → Program A x → Handoff → Type _
    Over p = fiber (outcome p)

    Observe : ∀ {x q} → Program A x → (Handoff → Type q) → Type _
    Observe p Q = Σ[ u ∈ Play p ] Q (outcome p u)

    partition : ∀ {x q} (p : Program A x) (Q : Handoff → Type q) →
      Observe p Q ≃ (Σ[ t ∈ Handoff ] (Over p t × Q t))
    partition p Q = partitionBy (outcome p) Q

    module Replace {x y} (p : Program A x) (p′ : Program A y) where
      -- Equivalent spaces may contain many different histories for the
      -- same answer. Identifying only whether a handoff occurred is weaker.
      Same = (t : Handoff) → Over p t ≃ Over p′ t

      indistinguishable : Same → ∀ {q} (Q : Handoff → Type q) → Observe p Q ≃ Observe p′ Q
      indistinguishable same Q = partition p Q
        ∙ₑ Σ-cong-equiv-snd (λ t → Σ-cong-equiv-fst {B = λ _ → Q t} (same t))
        ∙ₑ invEquiv (partition p′ Q)

      necessary : ((Q : Handoff → Type (ℓ-max w a)) → Observe p Q ≃ Observe p′ Q) → Same
      necessary tests t = tests (λ u → u ≡ t)

      -- A new outer continuation can perform effects based on the
      -- reconstructed source answer AND the private state returned at a
      -- particular target cut. No correspondence between its commands is
      -- assumed at any intermediate point of the two implementations.
      under-continuation : Same → ∀ {b} {B : World → Type b}
        (k : (z : World) → A z → Program B z) → Play (bind p k) ≃ Play (bind p′ k)
      under-continuation same k =
        P.sequence-equiv k p ∙ₑ indistinguishable same (λ t → Play (k (fst t) (snd t)))
                             ∙ₑ invEquiv (P.sequence-equiv k p′)

      contextual : Same → ∀ {b q} {B : World → Type b} (k : (z : World) → A z → Program B z)
        (Q : Σ World B → Type q) → Obs (bind p k) Q ≃ Obs (bind p′ k) Q
      contextual same k Q = invEquiv (Subsequent.pasting k Q p)
        ∙ₑ indistinguishable same (Subsequent.later k Q) ∙ₑ Subsequent.pasting k Q p′

      -- The converse already follows from identity continuation and a
      -- test for a chosen handoff. This detects the proof-relevant fiber,
      -- including different residual runs producing the same output.
      complete : ((k : (z : World) → A z → Program A z) (Q : Handoff → Type (ℓ-max w a))
                   → Obs (bind p k) Q ≃ Obs (bind p′ k) Q) → Same
      complete contexts = necessary λ Q →
        pathToEquiv (cong (λ s → Obs s Q) (sym (P.bind-unit p)))
        ∙ₑ contexts (λ _ → ret) Q
        ∙ₑ pathToEquiv (cong (λ s → Obs s Q) (P.bind-unit p′))

module At {w c r v d u : Level} (S : RP.Signature w c r) (T : RP.Signature v d u) where
  module X = ResidentHandler.Between S T
  module C = Checkpoints T

  module Call {e a b} (H : X.Handler e) {x y} {A : X.L.World → Type a} {B : X.R.World → Type b}
              (h : X.Handler.State H x y) (o : X.L.Command x)
              (f : (v : X.L.Answer x o) → X.L.Program A (X.L.next x o v))
              (k : X.Using.Tail H A B) where
    module U = X.Using H
    operation = U.interpret h o

    continueAt : (y′ : X.R.World) → U.Response x o y′ → X.R.Program B y′
    continueAt y′ (v , h′) = U.runWith (f v) h′ k
    module Waiting = C.Pending continueAt

    reachable : (n : ℕ) (s : C.Trace n operation) →
      fiber (Waiting.inspect n operation) s ≃ X.R.Play (Waiting.resume n operation s)
    reachable = λ n → Waiting.completions n operation

    -- This is a receipt of the interpreted source call itself. Completing
    -- the remaining foreign requests runs f with the returned relation state.
    replay-call : (n : ℕ) (s : C.Trace n operation) → X.R.Play (Waiting.resume n operation s)
                → X.R.Play (U.runWith (X.L.call o f) h k)
    replay-call n s u = Waiting.replay n operation (s , u)

    -- Replacing an unfinished operation can change the current target
    -- cut. The return boundary records both the eventual target cut and
    -- the source answer with its evidence linking the two future worlds.
    module Regraft (n : ℕ) (s : C.Trace n operation) {y′}
                   (donor : X.R.Program (U.Response x o) y′) where
      old = snd (C.after n operation s)
      module R = C.Boundary.Replace (U.Response x o) old donor

      run-at-new-cut : R.Same → ∀ {q} (Q : Σ X.R.World B → Type q) →
        fiber (λ (u : C.Obs (U.runWith (X.L.call o f) h k) Q) →
                 Waiting.inspect n operation (fst u)) s ≃ C.Obs (X.R.bind donor continueAt) Q
      run-at-new-cut same Q = Waiting.observed-completions n operation s Q
                              ∙ₑ R.contextual same continueAt Q
