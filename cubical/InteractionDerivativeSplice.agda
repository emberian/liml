{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeSplice where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; take; drop; length)
open import Cubical.Data.List.Properties using (++-assoc; takeLength++; dropLength++; map++)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Properties using (snotz; znots)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
import InteractionDerivative as D

-- An edit identifies a particular occurrence of the removed segment.
-- Repeated equal rows remain separate occurrences. Applying the edit
-- consumes its anchor without searching or testing row equality.
record Splice {a} {A : Type a} (xs : List A) : Type a where
  constructor replace
  field
    before removed inserted after : List A
    anchor : before ++ removed ++ after ≡ xs

edited : ∀ {a} {A : Type a} {xs : List A} → Splice xs → List A
edited (replace l old new r _) = l ++ new ++ r

Lists : ∀ {a} (A : Type a) → D.Edits a a
Lists A .D.Edits.State = List A
Lists A .D.Edits.Delta = Splice
Lists A .D.Edits.apply _ = edited

record Packet {a} (A : Type a) : Type a where
  constructor splice-at
  field
    offset : ℕ
    erased emitted : List A

packet : ∀ {a} {A : Type a} {xs : List A} → Splice xs → Packet A
packet (replace l old new _ _) = splice-at (length l) old new

install : ∀ {a} {A : Type a} → Packet A → List A → List A
install (splice-at i old new) xs = take i xs ++ new ++ drop (length old) (drop i xs)

install-exact : ∀ {a} {A : Type a} {xs : List A} (e : Splice xs) → install (packet e) xs ≡ edited e
install-exact (replace l old new r h) = cong (install (splice-at (length l) old new)) (sym h)
  ∙ cong₂ (λ prefix suffix → prefix ++ new ++ suffix) (takeLength++ {xs = l} (old ++ r))
      (cong (drop (length old)) (dropLength++ l) ∙ dropLength++ old)

-- A transclusion may contribute any number of rows per source cell.
-- Mapping and visibility filtering are the singleton and optional cases.
expand : ∀ {a b} {A : Type a} {B : Type b} → (A → List B) → List A → List B
expand f [] = []
expand f (x ∷ xs) = f x ++ expand f xs

expand-append : ∀ {a b} {A : Type a} {B : Type b} (f : A → List B) (l r : List A) →
  expand f (l ++ r) ≡ expand f l ++ expand f r
expand-append f [] r = refl
expand-append f (x ∷ l) r = cong (f x ++_) (expand-append f l r) ∙ sym (++-assoc (f x) _ _)

module Through {a b} {A : Type a} {B : Type b} (project : List A → List B)
    (append : (l r : List A) → project (l ++ r) ≡ project l ++ project r) where
  private
    split : (l m r : List A) → project (l ++ m ++ r) ≡ project l ++ project m ++ project r
    split l m r = append l (m ++ r) ∙ cong (project l ++_) (append m r)

  edit : ∀ {xs} → Splice xs → Splice (project xs)
  edit (replace l old new r h) = replace (project l) (project old) (project new) (project r)
    (sym (split l old r) ∙ cong project h)

  view : D.View (Lists A) (Lists B)
  view .D.View.render = project
  view .D.View.derive _ = edit
  view .D.View.exact _ (replace l old new r _) = sym (split l new r)

  -- With the cached output rank of an anchor, the emitted wire packet
  -- needs only the cut and inserted source segments. Its construction
  -- never inspects either unchanged side or the complete screenshot.
  emit : ℕ → List A → List A → Packet B
  emit rank old new = splice-at rank (project old) (project new)

  emit-exact : ∀ {xs} (e : Splice xs) (rank : ℕ) → rank ≡ length (project (Splice.before e)) →
    emit rank (Splice.removed e) (Splice.inserted e) ≡ packet (edit e)
  emit-exact e rank h i = emit (h i) (Splice.removed e) (Splice.inserted e)

  apply-local : ∀ {xs} (e : Splice xs) (rank : ℕ) → rank ≡ length (project (Splice.before e)) →
    install (emit rank (Splice.removed e) (Splice.inserted e)) (project xs) ≡ project (edited e)
  apply-local {xs} e rank h = cong (λ p → install p (project xs)) (emit-exact e rank h)
    ∙ install-exact (edit e) ∙ D.View.exact view xs e

module Transclude {a b} {A : Type a} {B : Type b} (f : A → List B) = Through (expand f) (expand-append f)
module MapRows {a b} {A : Type a} {B : Type b} (f : A → B) = Through (map f) (λ l r → sym (map++ f l r))

module Filter {a} {A : Type a} (keep : A → Bool) where
  private
    when-visible : Bool → A → List A
    when-visible false _ = []
    when-visible true x = x ∷ []
  open Transclude (λ x → when-visible (keep x) x) public

-- Fusion identifies the actual packets, including their numeric ranks
-- and removed rows, when a transclusion is followed by a transclusion.
module Compose {a b c} {A : Type a} {B : Type b} {C : Type c} (f : A → List B) (g : B → List C) where
  module First = Transclude f
  module Second = Transclude g
  module Fused = Transclude (λ x → expand g (f x))

  fuse : (xs : List A) → expand g (expand f xs) ≡ expand (λ x → expand g (f x)) xs
  fuse [] = refl
  fuse (x ∷ xs) = expand-append g (f x) (expand f xs) ∙ cong (expand g (f x) ++_) (fuse xs)

  packets : ∀ {xs} (e : Splice xs) → packet (Second.edit (First.edit e)) ≡ packet (Fused.edit e)
  packets (replace l old new r p) i = splice-at (length (fuse l i)) (fuse old i) (fuse new i)

-- An interface that can insert one distinguishable marker can recover
-- the visible rank from its new screen, even for rows without decidable
-- equality. A summary sufficient for that interface must retain this rank.
module Rank {a} (A : Type a) where
  Tagged = A ⊎ Unit

  first-marker : List Tagged → ℕ
  first-marker [] = 0
  first-marker (inl _ ∷ xs) = suc (first-marker xs)
  first-marker (inr _ ∷ _) = 0

  marked : List A → List A → List Tagged
  marked l r = map inl l ++ inr tt ∷ map inl r

  recover : (l r : List A) → first-marker (marked l r) ≡ length l
  recover [] r = refl
  recover (x ∷ l) r = cong suc (recover l r)

  necessary : ∀ {s} {Summary : Type s} (save : List A → List A → Summary)
    (insert-marker : List A → Summary → List Tagged) →
    ((l r : List A) → insert-marker (l ++ r) (save l r) ≡ marked l r) →
    (l r : List A) → first-marker (insert-marker (l ++ r) (save l r)) ≡ length l
  necessary save insert-marker correct l r = cong first-marker (correct l r) ∙ recover l r

module Frustum where
  -- The camera culls an object outside its frustum. A visible mesh may
  -- contribute several draw rows. Shading changes the value of each row.
  data Object : Type where
    outside mesh : List ℕ → Object

  visible : Object → Bool
  visible (outside _) = false
  visible (mesh _) = true
  geometry : Object → List ℕ
  geometry (outside vertices) = vertices
  geometry (mesh vertices) = vertices

  module Camera = Filter visible
  module Draw = Transclude geometry
  module Shade = MapRows suc

  viewport : D.View (Lists Object) (Lists ℕ)
  viewport = Camera.view D.then Draw.view D.then Shade.view
  screen = D.render viewport
  change = D.derive viewport

  old-object = mesh (0 ∷ 0 ∷ [])
  culled-object = outside (99 ∷ [])
  addition = mesh (1 ∷ []) ∷ []
  behind = culled-object ∷ old-object ∷ []
  in-front = old-object ∷ culled-object ∷ []

  behind-edit : Splice behind
  behind-edit = replace (culled-object ∷ []) [] addition (old-object ∷ []) refl
  front-edit : Splice in-front
  front-edit = replace (old-object ∷ []) [] addition (culled-object ∷ []) refl

  redraw : Splice behind
  redraw = replace (culled-object ∷ []) (old-object ∷ [])
                   (mesh (3 ∷ []) ∷ outside (20 ∷ []) ∷ mesh (4 ∷ []) ∷ []) [] refl
  redraw-packet : packet (change behind redraw) ≡ splice-at 0 (1 ∷ 1 ∷ []) (4 ∷ 5 ∷ [])
  redraw-packet = refl

  same-screen : screen behind ≡ screen in-front
  same-screen = refl
  same-intent : packet behind-edit ≡ packet front-edit
  same-intent = refl

  behind-packet : packet (change behind behind-edit) ≡ splice-at 0 [] (2 ∷ [])
  behind-packet = refl
  front-packet : packet (change in-front front-edit) ≡ splice-at 2 [] (2 ∷ [])
  front-packet = refl
  behind-installed : install (packet (change behind behind-edit)) (screen behind) ≡ 2 ∷ 1 ∷ 1 ∷ []
  behind-installed = refl
  front-installed : install (packet (change in-front front-edit)) (screen in-front) ≡ 1 ∷ 1 ∷ 2 ∷ []
  front-installed = refl

  -- The same request inserts after one source object in both scenes. The
  -- source object's hidden geometry changes the resulting insertion rank.
  no-screen-derivative : (infer : List ℕ → Packet Object → Packet ℕ) →
    ((xs : List Object) (e : Splice xs) → infer (screen xs) (packet e) ≡ packet (change xs e)) → ⊥
  no-screen-derivative infer correct = znots (cong Packet.offset
    (sym (correct behind behind-edit) ∙ correct in-front front-edit))

  -- The refreshed screens themselves differ, even for consumers that do
  -- not expose packets and may choose a different patch representation.
  no-screen-refresh : (infer : List ℕ → Packet Object → List ℕ) →
    ((xs : List Object) (e : Splice xs) → infer (screen xs) (packet e) ≡ screen (edited e)) → ⊥
  no-screen-refresh infer correct = snotz (cong (λ xs → predℕ (first xs))
    (sym (correct behind behind-edit) ∙ correct in-front front-edit))
    where
    first : List ℕ → ℕ
    first [] = 0
    first (x ∷ _) = x
