{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTraceGrid where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T
import GenerativeConcurrentKeyTrace as J
import GenerativeKeyTraceMerge as M
import GenerativeWireImage as I
import GenerativeKeyCheckpoint as Key

Site = List ℕ

-- Label by occurrence alone. The whole intermediate term changes when
-- performed after the other branch, even though the occurrence survives.
data Acts {Γ a} : List Site → N.ExprCode Γ a → N.ExprCode Γ a → Type where
  idle : ∀ {x} → Acts [] x x
  act : ∀ {p ps x y z} → K.Step p x y → Acts ps y z → Acts (p ∷ ps) x z

sites = map T.Stop.occurrence

actions : ∀ {Γ a ss} {x y : N.ExprCode Γ a} → T.Steps ss x y → Acts (sites ss) x y
actions T.done = idle
actions (T.more e _ t) = act e (actions t)

notes : ∀ {Γ a ps} {x y : N.ExprCode Γ a} → Acts ps x y → List T.Stop
notes idle = []
notes (act {p} {y = v} _ t) = T.stop p (T.code v) ∷ notes t

note-sites : ∀ {Γ a ps} {x y : N.ExprCode Γ a} (run : Acts ps x y) → sites (notes run) ≡ ps
note-sites idle = refl
note-sites (act {p} e run) = cong (p ∷_) (note-sites run)

recorded : ∀ {Γ a ps} {x y : N.ExprCode Γ a} (run : Acts ps x y) → T.Steps (notes run) x y
recorded idle = T.done
recorded (act e t) = T.more e refl (recorded t)

data Clear (p : Site) : List Site → Type where
  end : Clear p []
  each : ∀ {q qs} → J.Apart p q → Clear p qs → Clear p (q ∷ qs)

data Disjoint : List Site → List Site → Type where
  no-rows : ∀ {qs} → Disjoint [] qs
  row : ∀ {p ps qs} → Clear p qs → Disjoint ps qs → Disjoint (p ∷ ps) qs

-- Internal dependencies within either branch remain unrestricted. A
-- contraction can create the redex used by the next step of that branch.
track : ∀ {p qs Γ a} {x y z : N.ExprCode Γ a} → Clear p qs → K.Step p x y → Acts qs x z →
  Σ[ w ∈ N.ExprCode Γ a ] Acts qs y w × K.Step p z w
track end e idle = _ , idle , e
track (each h hs) e (act f fs) with J.commute h e f
... | _ , across , down with track hs down fs
...   | _ , rest , finish = _ , act across rest , finish

grid : ∀ {ps qs Γ a} {x y z : N.ExprCode Γ a} → Disjoint ps qs → Acts ps x y → Acts qs x z →
  Σ[ w ∈ N.ExprCode Γ a ] Acts qs y w × Acts ps z w
grid no-rows idle r = _ , r , idle
grid (row hs rows) (act e tail) r with track hs e r
... | _ , across , down with grid rows tail across
...   | _ , r-after-l , lrest-after-r = _ , r-after-l , act down lrest-after-r

private
  both : ∀ {A B C : Type} → (A → B → C) → Maybe A → Maybe B → Maybe C
  both f (just a) (just b) = just (f a b)
  both _ _ _ = nothing

  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind (just a) f = f a
  bind nothing _ = nothing

clear? : (p : Site) (qs : List Site) → Maybe (Clear p qs)
clear? p [] = just end
clear? p (q ∷ qs) = both each (M.apart p q) (clear? p qs)

disjoint? : (ps qs : List Site) → Maybe (Disjoint ps qs)
disjoint? [] _ = just no-rows
disjoint? (p ∷ ps) qs = both row (clear? p qs) (disjoint? ps qs)

-- Only binary child addresses are reachable in an actual authored step.
private
  data Legal : Site → Type where
    root : Legal []
    child₀ : ∀ {p} → Legal p → Legal (0 ∷ p)
    child₁ : ∀ {p} → Legal p → Legal (1 ∷ p)

  legal : ∀ {Γ a p} {x y : N.ExprCode Γ a} → K.Step p x y → Legal p
  legal K.βfun = root
  legal K.βfst = root
  legal K.βsnd = root
  legal (K.lambda e) = child₀ (legal e)
  legal (K.function e) = child₀ (legal e)
  legal (K.argument e) = child₁ (legal e)
  legal (K.left e) = child₀ (legal e)
  legal (K.right e) = child₁ (legal e)
  legal (K.first e) = child₀ (legal e)
  legal (K.second e) = child₀ (legal e)
  legal (K.ascribe e) = child₀ (legal e)

  apart-computes : ∀ {p q} → Legal p → (h : J.Apart p q) → M.apart p q ≡ just h
  apart-computes _ J.left-right = refl
  apart-computes _ J.right-left = refl
  apart-computes (child₀ wp) (J.below h) = cong (map-Maybe J.below) (apart-computes wp h)
  apart-computes (child₁ wp) (J.below h) = cong (map-Maybe J.below) (apart-computes wp h)

  clear-computes : ∀ {p qs} → Legal p → (h : Clear p qs) → clear? p qs ≡ just h
  clear-computes wp end = refl
  clear-computes wp (each a rest) = cong₂ (both each) (apart-computes wp a) (clear-computes wp rest)

disjoint-computes : ∀ {Γ a ps qs} {x y : N.ExprCode Γ a} → Acts ps x y →
  (h : Disjoint ps qs) → disjoint? ps qs ≡ just h
disjoint-computes idle no-rows = refl
disjoint-computes (act e tail) (row h rest) =
  cong₂ (both row) (clear-computes (legal e) h) (disjoint-computes tail rest)

record Meeting {im : I.Image} (o : I.Origin im) (common left right : List T.Stop) : Type where
  field
    independent : Disjoint (sites left) (sites right)
    merged : N.ExprCode (I.Image.spine im) L.key
    after-left after-right : List T.Stop
    lr : T.Steps (common ++ (left ++ after-left)) (Key.original-key o) merged
    rl : T.Steps (common ++ (right ++ after-right)) (Key.original-key o) merged
    right-order : sites after-left ≡ sites right
    left-order : sites after-right ≡ sites left

complete : ∀ {im} {o : I.Origin im} {common left right u v w} →
  T.Steps common (Key.original-key o) u → T.Steps left u v → T.Steps right u w →
  Disjoint (sites left) (sites right) → Meeting o common left right
complete prefix l r sep with grid sep (actions l) (actions r)
... | z , append-r , append-l = record
      { independent = sep ; merged = z
      ; after-left = notes append-r ; after-right = notes append-l
      ; lr = T.append prefix (T.append l (recorded append-r))
      ; rl = T.append prefix (T.append r (recorded append-l))
      ; right-order = note-sites append-r ; left-order = note-sites append-l
      }

merge : {im : I.Image} (o : I.Origin im) (common left right : List T.Stop) →
  Maybe (Meeting o common left right)
merge {im} o common left right =
  bind (T.verify im o common) λ { (u , pre) →
  bind (T.read u left) λ { (_ , l) →
  bind (T.read u right) λ { (_ , r) →
  map-Maybe (complete pre l r) (disjoint? (sites left) (sites right)) } } }

-- Every replayable independent pair is accepted by the actual decoder.
merge-computes : ∀ {im} (o : I.Origin im) {common left right u v w}
  (pre : T.Steps common (Key.original-key o) u) (l : T.Steps left u v) (r : T.Steps right u w)
  (sep : Disjoint (sites left) (sites right)) →
  merge o common left right ≡ just (complete pre l r sep)
merge-computes o {left = left} {right} {u} pre l r sep =
  cong (λ m → bind m λ { (x , h) → bind (T.read x left) λ { (_ , s) →
    bind (T.read x right) λ { (_ , t) → map-Maybe (complete h s t) (disjoint? (sites left) (sites right)) } } })
    (T.read-computes pre)
  ∙ cong (λ m → bind m λ { (_ , s) → bind (T.read u right) λ { (_ , t) →
    map-Maybe (complete pre s t) (disjoint? (sites left) (sites right)) } }) (T.read-computes l)
  ∙ cong (λ m → bind m λ { (_ , t) →
    map-Maybe (complete pre l t) (disjoint? (sites left) (sites right)) }) (T.read-computes r)
  ∙ cong (map-Maybe (complete pre l r)) (disjoint-computes (actions l) sep)

-- A stop's occurrence already comes from the checked opposite branch.
-- Return its replacement intermediate as a length-prefixed word vector.
pack : List T.Stop → List ℕ
pack [] = []
pack (T.stop _ ws ∷ more) = length ws ∷ (ws ++ pack more)

merge-words : (im : I.Image) (common left right : List T.Stop) → List ℕ
merge-words im common left right with I.open-image im
... | no _ = []
... | yes o with merge o common left right
...   | nothing = []
...   | just z = 1 ∷ (pack (Meeting.after-left z) ++ pack (Meeting.after-right z))
