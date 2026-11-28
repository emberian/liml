{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import GenerativeGuardedFamily as Lang
import GenerativeGuardedFamilyWireSubject as Raw
import GenerativeObservationSource as S
import GenerativeObservationArchive as Archive
import GenerativeTelescope as G
open import GenerativeTelescopeContext using (ctx-refl)

private
  together : ∀ {P Q : Type} → Dec P → Dec Q → Dec (P × Q)
  together (no bad) _ = no (λ h → bad (fst h))
  together (yes _) (no bad) = no (λ h → bad (snd h))
  together (yes p) (yes q) = yes (p , q)

module Language (sig : Lang.Signature) where
  open Lang.Language sig

  -- Each call and declaration retains its own evidence in precisely the
  -- place where it was checked. Observation variables are signature-scoped;
  -- the independent key and ticket trees are unindexed before admission.
  module Checks {P : Type} (Good : P → Type) where
    FamilyOK : ∀ {Ω} → Family P Ω → Type
    FamilyOK one = Unit
    FamilyOK (same _ _) = Unit
    FamilyOK (both a b) = FamilyOK a × FamilyOK b
    FamilyOK (ask _ p b) = Good p × FamilyOK b
    FamilyOK (each _ p b) = Good p × FamilyOK b

    ScopeOK : ∀ {Ω} → Scope P Ω → Type
    ScopeOK root = Unit
    ScopeOK (inspected t _ p) = ScopeOK t × Good p
    ScopeOK (assumed t a) = ScopeOK t × FamilyOK a

    module Decide (check : (p : P) → Dec (Good p)) where
      family : ∀ {Ω} (a : Family P Ω) → Dec (FamilyOK a)
      family one = yes tt
      family (same _ _) = yes tt
      family (both a b) = together (family a) (family b)
      family (ask _ p b) = together (check p) (family b)
      family (each _ p b) = together (check p) (family b)

      scope : ∀ {Ω} (t : Scope P Ω) → Dec (ScopeOK t)
      scope root = yes tt
      scope (inspected t _ p) = together (scope t) (check p)
      scope (assumed t a) = together (scope t) (family a)

    module Build {ℓ} {R : Type ℓ} (f : (p : P) → Good p → R) where
      family : ∀ {Ω} (a : Family P Ω) → FamilyOK a → Family R Ω
      family one _ = one
      family (same x y) _ = same x y
      family (both a b) (h , k) = both (family a h) (family b k)
      family (ask m p b) (h , k) = ask m (f p h) (family b k)
      family (each m p b) (h , k) = each m (f p h) (family b k)

      scope : ∀ {Ω} (t : Scope P Ω) → ScopeOK t → Scope R Ω
      scope root _ = root
      scope (inspected t m p) (h , k) = inspected (scope t h) m (f p k)
      scope (assumed t a) (h , k) = assumed (scope t h) (family a k)

    module Map {ℓ κ} {R : Type ℓ} {U : Type κ} (f : (p : P) → Good p → R) (g : R → U) where
      family-map : ∀ {Ω} (a : Family P Ω) (h : FamilyOK a) →
        map-family g (Build.family f a h) ≡ Build.family (λ p x → g (f p x)) a h
      family-map one h = refl
      family-map (same x y) h = refl
      family-map (both a b) (h , k) i = both (family-map a h i) (family-map b k i)
      family-map (ask m p b) (h , k) i = ask m (g (f p h)) (family-map b k i)
      family-map (each m p b) (h , k) i = each m (g (f p h)) (family-map b k i)

      scope-map : ∀ {Ω} (t : Scope P Ω) (h : ScopeOK t) →
        map-scope g (Build.scope f t h) ≡ Build.scope (λ p x → g (f p x)) t h
      scope-map root h = refl
      scope-map (inspected t m p) (h , k) i = inspected (scope-map t h i) m (g (f p k))
      scope-map (assumed t a) (h , k) i = assumed (scope-map t h i) (family-map a k i)

    module Recheck {ℓ} {R : Type ℓ} (run : (p : P) → Good p → R)
        (agrees : (p : P) (h k : Good p) → run p h ≡ run p k) where
      family : ∀ {Ω} (a : Family P Ω) (h k : FamilyOK a) → Build.family run a h ≡ Build.family run a k
      family one _ _ = refl
      family (same _ _) _ _ = refl
      family (both a b) (h , j) (k , l) i = both (family a h k i) (family b j l i)
      family (ask m p b) (h , j) (k , l) i = ask m (agrees p h k i) (family b j l i)
      family (each m p b) (h , j) (k , l) i = each m (agrees p h k i) (family b j l i)

      scope : ∀ {Ω} (t : Scope P Ω) (h k : ScopeOK t) → Build.scope run t h ≡ Build.scope run t k
      scope root _ _ = refl
      scope (inspected t m p) (h , j) (k , l) i = inspected (scope t h k i) m (agrees p j l i)
      scope (assumed t a) (h , j) (k , l) i = assumed (scope t h k i) (family a j l i)

    module Keep (read : (p : P) → Good p → P) (exact : (p : P) (h : Good p) → read p h ≡ p) where
      family : ∀ {Ω} (a : Family P Ω) (h : FamilyOK a) → Build.family read a h ≡ a
      family one _ = refl
      family (same _ _) _ = refl
      family (both a b) (h , k) i = both (family a h i) (family b k i)
      family (ask m p b) (h , k) i = ask m (exact p h i) (family b k i)
      family (each m p b) (h , k) i = each m (exact p h i) (family b k i)

      scope : ∀ {Ω} (t : Scope P Ω) (h : ScopeOK t) → Build.scope read t h ≡ t
      scope root _ = refl
      scope (inspected t m p) (h , k) i = inspected (scope t h i) m (exact p k i)
      scope (assumed t a) (h , k) i = assumed (scope t h i) (family a k i)

    module Image {Q : Type} (quoteP : Q → P) where
      module Admit (complete : (p : Q) → Good (quoteP p)) where
        family : ∀ {Ω} (a : Family Q Ω) → FamilyOK (map-family quoteP a)
        family one = tt
        family (same _ _) = tt
        family (both a b) = family a , family b
        family (ask _ p b) = complete p , family b
        family (each _ p b) = complete p , family b

        scope : ∀ {Ω} (t : Scope Q Ω) → ScopeOK (map-scope quoteP t)
        scope root = tt
        scope (inspected t _ p) = scope t , complete p
        scope (assumed t a) = scope t , family a

      -- The receiver can choose any successful derivation for every leaf.
      -- A path for its leaf result lifts across all later observations and
      -- assumptions, fixing every method, variable, and literal in the tree.
      module Returned {ℓ} {R : Type ℓ} (run : (p : P) → Good p → R) (expected : Q → R)
          (agrees : (p : Q) (h : Good (quoteP p)) → run (quoteP p) h ≡ expected p) where
        family : ∀ {Ω} (a : Family Q Ω) (h : FamilyOK (map-family quoteP a)) →
          Build.family run (map-family quoteP a) h ≡ map-family expected a
        family one _ = refl
        family (same _ _) _ = refl
        family (both a b) (h , k) i = both (family a h i) (family b k i)
        family (ask m p b) (h , k) i = ask m (agrees p h i) (family b k i)
        family (each m p b) (h , k) i = each m (agrees p h i) (family b k i)

        scope : ∀ {Ω} (t : Scope Q Ω) (h : ScopeOK (map-scope quoteP t)) →
          Build.scope run (map-scope quoteP t) h ≡ map-scope expected t
        scope root _ = refl
        scope (inspected t m p) (h , k) i = inspected (scope t h i) m (agrees p k i)
        scope (assumed t a) (h , k) i = assumed (scope t h i) (family a k i)

  module At {Γ} (s : G.Tel Γ) (V : G.Valid s) where
    module R = Raw.At s
    module Written = Raw.Written {s = s}
    module Annotated = Checks R.Opening
    module Normal = Checks (Archive.At.InputOK s)

    module Receive = Annotated.Decide (R.receive V)
    module Reopen = Annotated.Build (λ _ → R.reopen V)
    module Packet = Annotated.Image Written.packet
    module Complete = Packet.Admit Written.admits

    module Normalize = Annotated.Build (λ _ → R.normal)
    module SameNormal = Annotated.Recheck (λ _ → R.normal) (λ _ → R.normal-equal)
    module Archived = Packet.Returned (λ _ → R.normal) Archive.quoteInput Written.archived

    module ReadNormal = Normal.Decide (Archive.At.checkInput s V)
    module OpenNormal = Normal.Build (Archive.At.openInput s)
    module NormalImage = Normal.Image (Archive.quoteInput {s = s})
    module NormalComplete = NormalImage.Admit (Archive.completeInput V (ctx-refl s) V)

    module Parsed = Annotated.Build (λ _ h → fst h)
    private
      module Emit = Annotated.Map (λ _ h → fst h) Raw.emit
      module Exact = Annotated.Keep (λ _ h → Raw.emit (fst h)) (λ _ h → fst (snd h))
      module N = Annotated.Map (λ _ → R.reopen V) Archive.quoteInput

    exact-family : ∀ {Ω} (a : Family Raw.Packet Ω) (h : Annotated.FamilyOK a) →
      map-family Raw.emit (Parsed.family a h) ≡ a
    exact-family a h = Emit.family-map a h ∙ Exact.family a h

    exact-scope : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : Annotated.ScopeOK t) →
      map-scope Raw.emit (Parsed.scope t h) ≡ t
    exact-scope t h = Emit.scope-map t h ∙ Exact.scope t h

    family-normal : ∀ {Ω} (a : Family Raw.Packet Ω) (h : Annotated.FamilyOK a) →
      map-family Archive.quoteInput (Reopen.family a h) ≡ Normalize.family a h
    family-normal = N.family-map

    scope-normal : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : Annotated.ScopeOK t) →
      map-scope Archive.quoteInput (Reopen.scope t h) ≡ Normalize.scope t h
    scope-normal = N.scope-map

    family-normal-admits : ∀ {Ω} (a : Family Raw.Packet Ω) (h : Annotated.FamilyOK a) →
      Normal.FamilyOK (Normalize.family a h)
    family-normal-admits a h = subst Normal.FamilyOK (family-normal a h) (NormalComplete.family (Reopen.family a h))

    scope-normal-admits : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : Annotated.ScopeOK t) →
      Normal.ScopeOK (Normalize.scope t h)
    scope-normal-admits t h = subst Normal.ScopeOK (scope-normal t h) (NormalComplete.scope (Reopen.scope t h))
