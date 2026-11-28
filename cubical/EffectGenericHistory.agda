{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericHistory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Empty.Base using (⊥)
import ReflectedRelationBase
import ReflectedCommandRelations

module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G : ReflectedRelationBase.Over.Ground Atom Edge m) where
  module O = ReflectedRelationBase.Over Atom Edge
  module S = O.S
  module Real = O.Sem G
  open O.Ground G public using (World; Ticket; policy)

  Grant = Σ World Ticket

  record Inventory : Type (ℓ-suc m) where
    field
      Slot : Type m
      entry : Slot → Grant

  Origin : Inventory → Grant → Type m
  Origin I g = Σ[ s ∈ Inventory.Slot I ] Inventory.entry I s ≡ g

  Index : List Grant → Type m
  Index [] = Lift ⊥
  Index (_ ∷ gs) = Unit* {m} ⊎ Index gs

  first : ∀ {g gs} → Index (g ∷ gs)
  first = inl tt*

  later : ∀ {g gs} → Index gs → Index (g ∷ gs)
  later = inr

  at : (gs : List Grant) → Index gs → Grant
  at [] i = Cubical.Data.Empty.Base.rec (lower i)
  at (g ∷ gs) (inl _) = g
  at (g ∷ gs) (inr i) = at gs i

  Covers : Inventory → List Grant → Type m
  Covers I gs = (i : Index gs) → Origin I (at gs i)

  extend : Inventory → List Grant → Inventory
  Inventory.Slot (extend I gs) = Inventory.Slot I ⊎ Index gs
  Inventory.entry (extend I gs) (inl s) = Inventory.entry I s
  Inventory.entry (extend I gs) (inr i) = at gs i

  supplies : (I : Inventory) (gs : List Grant) → Covers (extend I gs) gs
  supplies I gs i = inr i , refl

  -- Inspect the actual service search up to one unanswered call. The final
  -- call has spent its warrant, but contributes no reply to this history.
  Pending : ∀ {A : World → Type m} {x} → Real.P.Program A x → Type m
  Pending (Real.P.ret _) = Lift ⊥
  Pending (Real.P.call o k) = Unit* {m} ⊎ (Σ[ u ∈ Ticket (fst o) ] Pending (k u))

  before : ∀ {A : World → Type m} {x} (p : Real.P.Program A x) → Pending p → List Grant
  before (Real.P.ret _) z = Cubical.Data.Empty.Base.rec (lower z)
  before (Real.P.call o k) (inl _) = []
  before (Real.P.call o k) (inr (u , z)) = (fst o , u) ∷ before (k u) z

  spent : ∀ {A : World → Type m} {x} (p : Real.P.Program A x) → Pending p → Grant
  spent (Real.P.ret _) z = Cubical.Data.Empty.Base.rec (lower z)
  spent {x = x} (Real.P.call (q , w , r) k) (inl _) = policy x q , w
  spent (Real.P.call _ k) (inr (u , z)) = spent (k u) z

  received : ∀ {A : World → Type m} {x} (p : Real.P.Program A x) → Real.P.Play p → List Grant
  received (Real.P.ret _) _ = []
  received (Real.P.call o k) (v , ρ) = (fst o , v) ∷ received (k v) ρ

  module Basis (I : Inventory) where
    open Inventory I
    Symbol : World → Type m
    Symbol x = Σ[ s ∈ Slot ] fst (entry s) ≡ x

    read : (x : World) → Symbol x → Ticket x
    read x (s , p) = subst Ticket p (snd (entry s))

    ground : O.Ground m
    ground = record G { Ticket = Symbol }

    graph : O.GroundRel ground G m
    graph = record
      { WorldR = _≡_
      ; TicketR = λ {x} p u v → PathP (λ i → Ticket (p i)) (read x u) v
      ; policyR = λ p q i → policy (p i) (q i)
      ; pointR = λ _ → refl
      ; edgeR = λ _ _ _ _ → refl
      }

    module R = ReflectedCommandRelations.Interpret.For Atom Edge ground G graph
    module Sym = O.Sem ground

    at-origin : ∀ {x y} (p : x ≡ y) (u : Ticket y) → Origin I (y , u) →
      Σ[ v ∈ Symbol x ] PathP (λ i → Ticket (p i)) (read x v) u
    at-origin {x} p = J
      (λ y p′ → (u : Ticket y) → Origin I (y , u) →
        Σ[ v ∈ Symbol x ] PathP (λ i → Ticket (p′ i)) (read x v) u)
      (λ u (s , h) → (s , cong fst h) , fromPathP (λ i → snd (h i))) p

    provenance : ∀ {x y} (p : x ≡ y) (v : Symbol x) {u : Ticket y} →
      PathP (λ i → Ticket (p i)) (read x v) u → Origin I (y , u)
    provenance p (s , t) h =
      s , ((λ i → t i , subst-filler Ticket t (snd (entry s)) i) ∙ (λ i → p i , h i))

    module Audit {A D : World → Type m}
                 (V : ∀ {x y} → x ≡ y → A x → D y → Type m) where
      module T = R.Obs.Lifted R.bridge V

      replay : ∀ {x y d p q} (h : T.ProgramR {x} {y} d p q) (τ : Real.P.Play q) →
        Covers I (received q τ) → Σ[ ρ ∈ Sym.P.Play p ] T.PlayR h ρ τ
      replay (T.retR _) τ supplied = tt* , tt*
      replay (T.callR o k) (u , τ) supplied with at-origin (fst o) u (supplied (inl tt*))
      ... | v , t with replay (k v u t) τ (λ j → supplied (inr j))
      ... | ρ , h = (v , ρ) , t , h

      justify : ∀ {x y d p q} (h : T.ProgramR {x} {y} d p q) (z : Pending q) →
        Covers I (before q z) → Origin I (spent q z)
      justify (T.retR _) z _ = Cubical.Data.Empty.Base.rec (lower z)
      justify {d = d} (T.callR {c = (q , w , r)} o k) (inl _) supplied =
        provenance (λ i → policy (d i) (fst o i)) w (fst (snd o))
      justify (T.callR o k) (inr (u , z)) supplied with at-origin (fst o) u (supplied (inl tt*))
      ... | v , t = justify (k v u t) z (λ j → supplied (inr j))

    module At {Γ : S.Con} {x : S.Key Γ} {a : S.Ty (S.names Γ)}
              (c : S.Cmd Γ x a) (γ : Sym.Env Γ) (δ : Real.Env Γ) (e : R.Core.envR Γ γ δ) where
      open Audit (R.resultR a {γ} {δ} e)
      p = Sym.execute c γ
      q = Real.execute c δ
      compare = R.executeR c {γ} {δ} e

      -- Every observed concrete action (including the very last warrant)
      -- is accounted for under this assignment of symbolic grants.
      warrant : (z : Pending q) → Covers I (before q z) → Origin I (spent q z)
      warrant = justify compare

      symbolic-execution : (τ : Real.P.Play q) → Covers I (received q τ) →
        Σ[ ρ ∈ Sym.P.Play p ] T.PlayR compare ρ τ
      symbolic-execution = replay compare

    module TicketResult {Γ : S.Con} {x : S.Key Γ} (output : S.Key (S.names Γ))
                        (c : S.Cmd Γ x (S.reply output)) (γ : Sym.Env Γ) (δ : Real.Env Γ)
                        (e : R.Core.envR Γ γ δ) where
      open At c γ δ e
      module T = R.Trace (S.reply output) {γ} {δ} e

      ending : (τ : Real.P.Play q) → Grant
      ending τ = Real.val-key output (δ , Real.P.end q τ) , Real.P.value q τ

      result : (τ : Real.P.Play q) → Covers I (received q τ) → Origin I (ending τ)
      result τ supplied with symbolic-execution τ supplied
      ... | ρ , t = provenance _ (Sym.P.value p ρ) (T.valueR {d = compare} {ρ = ρ} {τ = τ} t)
