{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericReassignment where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
import EffectGenericHistory
import ReflectedCommandRelations
import ReflectedRelationBase

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G : ReflectedRelationBase.Over.Ground Atom Edge m) where
  module H = EffectGenericHistory.For Atom Edge G
  open H using (World; Ticket; policy; Inventory)
  module O = H.O
  module S = H.S

  module Journal (F : World → Type m) where
    K : O.Ground m
    K = record G { Ticket = F }
    module M = O.Sem K

    -- Keep the value offered to the custodian and the answer that came
    -- back at this hop. Recording keys alone loses the authority trail.
    Row = Σ[ cut ∈ World ] Σ[ key ∈ World ] (F (policy cut key) × F key)
    record-run : ∀ {A : World → Type m} {x} (p : M.P.Program A x) → M.P.Play p → List Row
    record-run (M.P.ret _) _ = []
    record-run {x = x} (M.P.call (q , w , r) k) (v , tail) =
      (x , q , w , v) ∷ record-run (k v) tail

  module Across (F V : World → Type m) (act : (x : World) → F x → V x) where
    module L = Journal F
    module Tgt = Journal V

    graph : O.GroundRel L.K Tgt.K m
    graph = record
      { WorldR = _≡_
      ; TicketR = λ {x} p u v → PathP (λ i → V (p i)) (act x u) v
      ; policyR = λ p q i → policy (p i) (q i)
      ; pointR = λ _ → refl
      ; edgeR = λ _ _ _ _ → refl
      }

    module R = ReflectedCommandRelations.Interpret.For Atom Edge L.K Tgt.K graph

    row : L.Row → Tgt.Row
    row (x , q , w , v) = x , q , act (policy x q) w , act q v

    module Theater {A D : World → Type m}
                   (B : ∀ {x y} → x ≡ y → A x → D y → Type m) where
      module T = R.Obs.Lifted R.bridge B

      journal : ∀ {x y d p q} (h : T.ProgramR {x} {y} d p q)
                {ρ : L.M.P.Play p} {τ : Tgt.M.P.Play q} → T.PlayR h ρ τ →
                map row (L.record-run p ρ) ≡ Tgt.record-run q τ
      journal (T.retR _) rel = refl
      journal {d = cut} (T.callR o k) {v , ρ} {u , τ} (t , rel) i =
        (cut i , fst o i , fst (snd o) i , t i) ∷ journal (k v u t) {ρ} {τ} rel i

    module At {Γ x a} (c : S.Cmd Γ x a) {γ : L.M.Env Γ} {δ : Tgt.M.Env Γ}
              (e : R.Core.envR Γ γ δ) where
      module Theater′ = Theater (R.resultR a {γ} {δ} e)
      module T = Theater′.T
      comparison = R.executeR c {γ} {δ} e
      left = L.M.execute c γ
      right = Tgt.M.execute c δ

      replay : (ρ : L.M.P.Play left) → isContr (T.RightLifts comparison ρ)
      replay = T.unique-right (λ o v → isContrSinglP (λ i → V (fst o i)) (act _ v)) comparison

      writes : (ρ : L.M.P.Play left) (τ : Tgt.M.P.Play right) → T.PlayR comparison ρ τ →
        map row (L.record-run left ρ) ≡ Tgt.record-run right τ
      writes ρ τ = Theater′.journal comparison {ρ} {τ}

  -- A receipt chooses its own finite list of answer occurrences. Assign
  -- those occurrences and the lexical inputs to arbitrary new tickets.
  -- The resulting execution spends the reassigned warrants and receives
  -- the reassigned answers, in the same sequence of clocked calls.
  module Instantiate (I : Inventory) (V : World → Type m)
                     (put : (s : H.Inventory.Slot I) → V (fst (H.Inventory.entry I s))) where
    module B = H.Basis I
    apply : (x : World) → B.Symbol x → V x
    apply x (s , p) = subst V p (put s)

    module Original = Across B.Symbol Ticket B.read
    module Changed = Across B.Symbol V apply

    module At {Γ x a} (c : S.Cmd Γ x a)
              (γ : B.Sym.Env Γ) (δ : H.Real.Env Γ) (ε : Changed.Tgt.M.Env Γ)
              (old : B.R.Core.envR Γ γ δ) (new : Changed.R.Core.envR Γ γ ε) where
      module Capture = B.At c γ δ old
      module O-run = Original.At c {γ} {δ} old
      module N-run = Changed.At c {γ} {ε} new

      record Replay (τ : H.Real.P.Play Capture.q) : Type m where
        field
          symbols : B.Sym.P.Play Capture.p
          observed : O-run.T.PlayR O-run.comparison symbols τ
          same-history : map Original.row (Original.L.record-run Capture.p symbols) ≡
                         Original.Tgt.record-run Capture.q τ
          counterfactual : isContr (N-run.T.RightLifts N-run.comparison symbols)
          predicted-history : (r : N-run.T.RightLifts N-run.comparison symbols) →
            map Changed.row (Changed.L.record-run Capture.p symbols) ≡
            Changed.Tgt.record-run N-run.right (fst r)

      replay : (τ : H.Real.P.Play Capture.q) → H.Covers I (H.received Capture.q τ) → Replay τ
      replay τ available with Capture.symbolic-execution τ available
      ... | ρ , d = record
        { symbols = ρ
        ; observed = d
        ; same-history = O-run.writes ρ τ d
        ; counterfactual = N-run.replay ρ
        ; predicted-history = λ r → N-run.writes ρ (fst r) (snd r)
        }
