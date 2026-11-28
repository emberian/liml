{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTraceMerge where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; [_])
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeWireImage as I
import GenerativeKeyCheckpoint as Key
import GenerativeKeyTrace as T
import GenerativeConcurrentKeyTrace as J

apart : (p q : List ℕ) → Maybe (J.Apart p q)
apart (0 ∷ p) (1 ∷ q) = just J.left-right
apart (1 ∷ p) (0 ∷ q) = just J.right-left
apart (0 ∷ p) (0 ∷ q) = map-Maybe J.below (apart p q)
apart (1 ∷ p) (1 ∷ q) = map-Maybe J.below (apart p q)
apart _ _ = nothing

-- Completing the other branch retains the exact supplied first checkpoint
-- and writes the checked COMMON residual as the second checkpoint.
schedule : List T.Stop → T.Stop → T.Stop → List ℕ → List T.Stop
schedule prefix first second final = prefix ++ (first ∷ T.stop (T.Stop.occurrence second) final ∷ [])

record Meeting {im : I.Image} (o : I.Origin im) (prefix : List T.Stop) (l r : T.Stop) : Type where
  constructor meet
  field
    merged : N.ExprCode (I.Image.spine im) L.key
    lr : T.Steps (schedule prefix l r (T.code merged)) (Key.original-key o) merged
    rl : T.Steps (schedule prefix r l (T.code merged)) (Key.original-key o) merged

-- Both independently recorded terminals must replay from one specific
-- authored origin and its entire ordered ancestor. Equality of normalized
-- packet words or of terminal displays cannot discharge this boundary.
join : {im : I.Image} (o : I.Origin im) (ss : List T.Stop) (l r : T.Stop) → Maybe (Meeting o ss l r)
join {im} o ss l@(T.stop p lw) r@(T.stop q rw) with T.verify im o ss | apart p q
... | just (ancestor , prefix) | just h with T.read ancestor [ l ] | T.read ancestor [ r ]
...   | just (x , T.more first a T.done) | just (y , T.more second b T.done) =
    just (meet (fst square) (T.append prefix (T.more first a (T.more (fst (snd square)) refl T.done)))
      (T.append prefix (T.more second b (T.more (snd (snd square)) refl T.done))))
    where square = J.commute h first second
...   | _ | _ = nothing
join o ss l r | _ | _ = nothing

join-words : (im : I.Image) → List T.Stop → T.Stop → T.Stop → List ℕ
join-words im ss l r with I.open-image im
... | no _ = []
... | yes o with join o ss l r
...   | nothing = []
...   | just z = T.code (Meeting.merged z)
