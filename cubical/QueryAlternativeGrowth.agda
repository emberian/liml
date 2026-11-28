{-# OPTIONS --cubical --safe --guardedness #-}
module QueryAlternativeGrowth where

open import Cubical.Foundations.Prelude hiding (_▷_)
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2; isPropΠ3; isProp×)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import DerivedQueryCutoff as Cutoff

-- Every edge can name its issuer, case map, and evidence of admission.
-- A path preserves the actual successive edges, including parallel ones.
module Cuts {c e : Level} (World : Type c) (Step : World → World → Type e) where
  data History (start : World) : World → Type (ℓ-max c e) where
    here : History start start
    _▷_ : {x y : World} → History start x → Step x y → History start y
  infixl 4 _▷_

  join : {x y z : World} → History x y → History y z → History x z
  join first here = first
  join first (later ▷ edit) = join first later ▷ edit

  module Evidence {d} (F : World → Type d)
    (carry : {x y : World} → Step x y → F x → F y) where
    follow : {x y : World} → History x y → F x → F y
    follow here u = u
    follow (history ▷ e) u = carry e (follow history u)

    stages : {x y z : World} (first : History x y) (later : History y z) (u : F x) →
      follow (join first later) u ≡ follow later (follow first u)
    stages first here u = refl
    stages first (later ▷ e) u = cong (carry e) (stages first later u)

    record Policy (origin : World) : Type (ℓ-max c (ℓ-max e d)) where
      field
        pick : {y : World} → History origin y → F y
        respects : {x y : World} (h : History origin x) (e : Step x y) →
          carry e (pick h) ≡ pick (h ▷ e)
    open Policy

    extend : {x : World} → F x → Policy x
    pick (extend u) h = follow h u
    respects (extend u) h e = refl

    same : {x y : World} (p : Policy x) (h : History x y) →
      follow h (pick p here) ≡ pick p h
    same p here = refl
    same p (h ▷ e) = cong (carry e) (same p h) ∙ respects p h e

    recover : {x : World} (p : Policy x) → extend (pick p here) ≡ p
    pick (recover p i) h = same p h i
    respects (recover p i) h e j =
      compPath-filler (cong (carry e) (same p h)) (respects p h e) j i

    -- This equivalence includes the policy's edge comparisons even when
    -- each evidence type has higher paths. It applies to free histories.
    -- Identifying histories introduces separate agreement obligations.
    carried-policies : (x : World) → Policy x ≃ F x
    carried-policies x = isoToEquiv (iso (λ p → pick p here) extend (λ _ → refl) recover)

    -- A continuation can attach a second fiber of evidence to its specific
    -- first answer. Its update depends on the first answer before this edit.
    module Bind {k} (D : (x : World) → F x → Type k)
      (next : {x y : World} (e : Step x y) (u : F x) → D x u → D y (carry e u)) where
      lift-run : {x y : World} (h : History x y) (u : F x) → D x u → D y (follow h u)
      lift-run here u v = v
      lift-run (h ▷ e) u v = next e (follow h u) (lift-run h u v)

      lift-stages : {x y z : World} (h : History x y) (j : History y z) (u : F x) (v : D x u) →
        PathP (λ i → D z (stages h j u i))
          (lift-run (join h j) u v) (lift-run j (follow h u) (lift-run h u v))
      lift-stages h here u v = refl
      lift-stages h (j ▷ e) u v i = next e (stages h j u i) (lift-stages h j u v i)

-- A finite menu is inhabited and alternative occurrences have positions.
-- A growth map pins one destination occurrence of the *same value* per
-- source occurrence. The receiver may have other values or duplicate sites.
module Menus {a} (A : Type a) where
  Menu = Σ[ n ∈ ℕ ] (Fin.Fin (suc n) → A)
  Slot : Menu → Type₀
  Slot m = Fin.Fin (suc (fst m))
  Grow : Menu → Menu → Type a
  Grow m n = (i : Slot m) → Σ[ j ∈ Slot n ] snd m i ≡ snd n j

  one : A → Menu
  one x = zero , (λ _ → x)

  pair : A → A → Menu
  pair x y = suc zero , (λ i → pick (Fin.toℕ i))
    where
    pick : ℕ → A
    pick zero = x
    pick (suc _) = y

  admit : (m : Menu) (i : Slot m) → Grow (one (snd m i)) m
  admit m i _ = i , refl

  module Routes = Cuts Menu Grow
  module Selected = Routes.Evidence Slot (λ e i → fst (e i))

  -- Attach a proof-relevant check to each selected alternative. Its
  -- transport uses the value path declared by the actual growth map.
  module Predicate {b} (Good : A → Type b) where
    module Along = Selected.Bind (λ m i → Good (snd m i))
      (λ e i v → subst Good (snd (e i)) v)

  module Visible {v} {Z : Type v} (read : A → Z) where
    display : (m : Menu) → Z
    display m = read (snd m Fin.zero)

    Agrees : Type _
    Agrees = (x y : A) → read x ≡ read y

    -- The receiver decides which combinations of alternative proofs are
    -- admissible. Every singleton is available. Between admitted menus the
    -- operations may carry any value-preserving map of occurrences.
    -- Different occurrences may also map to the same receiver position.
    module Scope {j} (Allowed : Menu → Type j) (singleton : (a : A) → Allowed (one a)) where
      Cut = Σ Menu Allowed

      OnOverlap = (m : Menu) → Allowed m → (i j : Slot m) → read (snd m i) ≡ read (snd m j)

      Laws : (Cut → Z) → Type _
      Laws render = ((a : A) → render (one a , singleton a) ≡ read a) ×
        ((m n : Cut) → Grow (fst m) (fst n) → render m ≡ render n)
      Endpoint = Σ (Cut → Z) Laws

      at-origin : (out : Endpoint) (m : Cut) (i : Slot (fst m)) → fst out m ≡ read (snd (fst m) i)
      at-origin (r , base , edge) (m , ok) i =
        sym (edge (one value , singleton value) (m , ok) (admit m i)) ∙ base value
        where value = snd m i

      forced : Endpoint → OnOverlap
      forced p m ok i j = sym (at-origin p (m , ok) i) ∙ at-origin p (m , ok) j

      install : OnOverlap → Endpoint
      install coherent = (λ m → display (fst m)) , (λ _ → refl) , law
        where
        law : (m n : Cut) → Grow (fst m) (fst n) → display (fst m) ≡ display (fst n)
        law m (n , ok) e = cong read (snd (e Fin.zero)) ∙ coherent n ok (fst (e Fin.zero)) Fin.zero

      -- For set outputs, the selected receipt's public behavior descends
      -- to a function of the receiving menu precisely on these overlaps.
      module Sets (discrete-paths : isSet Z) where
        laws-prop : (r : Cut → Z) → isProp (Laws r)
        laws-prop r = isProp× (isPropΠ λ _ → discrete-paths _ _)
          (isPropΠ3 λ _ _ _ → discrete-paths _ _)

        unique : isProp Endpoint
        unique v w = Σ≡Prop laws-prop (funExt λ m →
          at-origin v m Fin.zero ∙ sym (at-origin w m Fin.zero))

        endpoint-policies : Endpoint ≃ OnOverlap
        endpoint-policies = propBiimpl→Equiv unique
          (isPropΠ λ _ → isPropΠ3 λ _ _ _ → discrete-paths _ _) forced install

    module Any = Scope (λ _ → Unit) (λ _ → tt)
    open Any using (Endpoint)

    forced : Endpoint → Agrees
    forced p x y = Any.forced p (pair x y) tt Fin.zero Fin.one

    install : Agrees → Endpoint
    install equal = Any.install (λ m _ i j → equal (snd m i) (snd m j))

    all-menus : isSet Z → Endpoint ≃ Agrees
    all-menus set = propBiimpl→Equiv (Any.Sets.unique set) (isPropΠ2 λ _ _ → set _ _) forced install

module Resident where
  open Cutoff.Example using (inspect; module Both)
  module M = Menus Bool

  private
    answer : Bool → Bool
    answer v = inspect {z = Both.report (v , tt*)} (Both.store (v , tt*) (tt* , tt*))
    publication : Bool → Bool
    publication v = snd (Both.report (v , tt*))

  module Reads = M.Visible answer
  module Publishes = M.Visible publication

  -- Each singleton has a determinate continuation. The shared two-proof
  -- menu would have to preserve both under its two honest inclusions.
  cannot-drop-origin : Reads.Any.Endpoint → ⊥
  cannot-drop-origin p = true≢false (Reads.forced p true false)

  published-at-every-menu : Publishes.Any.Endpoint
  published-at-every-menu = Publishes.install (λ _ _ → refl)

  -- The evidence-reading client becomes portable across a constrained
  -- receiver's openings. It may add another established proof at any
  -- position provided all visible alternatives return the same bit.
  Agreeing : M.Menu → Type
  Agreeing m = (i j : M.Slot m) → snd m i ≡ snd m j
  module Scoped = Reads.Scope Agreeing (λ _ _ _ → refl)
  within-scope : Scoped.Endpoint
  within-scope = Scoped.install (λ _ agree i j → cong answer (agree i j))
