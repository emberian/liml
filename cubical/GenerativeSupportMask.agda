{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportMask where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import PureLambdaDiscrete as D
import GenerativeRenamingReflection as Inj
open import GenerativeAnnotation

private variable
  Γ : L.Ctx
  a b : L.Ty

data Mask : L.Ctx → Type where
  nil : Mask L.∅
  mark : ∀ {Γ a} → Mask Γ → Bool → Mask (Γ L.▻ a)

empty : (Γ : L.Ctx) → Mask Γ
empty L.∅ = nil
empty (Γ L.▻ _) = mark (empty Γ) false

prefix : Mask (Γ L.▻ a) → Mask Γ
prefix (mark m _) = m

select : Mask Γ → L.Ctx
select nil = L.∅
select (mark m false) = select m
select (mark {a = a} m true) = select m L.▻ a

include : (m : Mask Γ) → L.Ren (select m) Γ
include nil ()
include (mark m false) v = L.vs (include m v)
include (mark m true) v = L.liftR (include m) v

injective : (m : Mask Γ) → Inj.Injective (include m)
injective nil ()
injective (mark m false) x y p = injective m x y (Inj.wk-injective (include m x) (include m y) p)
injective (mark m true) = Inj.lift-injective _ (injective m)

Le : Bool → Bool → Type
Le false y = Unit
Le true false = ⊥
Le true true = Unit

infix 4 _⊆_
_⊆_ : Mask Γ → Mask Γ → Type
nil ⊆ nil = Unit
mark m a ⊆ mark n b = (m ⊆ n) × Le a b

reflB : (x : Bool) → Le x x
reflB false = tt
reflB true = tt

reflM : (m : Mask Γ) → m ⊆ m
reflM nil = tt
reflM (mark m x) = reflM m , reflB x

least : (m : Mask Γ) → empty Γ ⊆ m
least nil = tt
least (mark m _) = least m , tt

private
  chain : (a b c : Bool) → Le a b → Le b c → Le a c
  chain false b c p q = tt
  chain true false c p q = rec p
  chain true true c p q = q

trans : (m n t : Mask Γ) → m ⊆ n → n ⊆ t → m ⊆ t
trans nil nil nil _ _ = tt
trans (mark m x) (mark n y) (mark t z) (p , a) (q , b) = trans m n t p q , chain x y z a b

union : Bool → Bool → Bool
union false y = y
union true y = true

join : Mask Γ → Mask Γ → Mask Γ
join nil nil = nil
join (mark m x) (mark n y) = mark (join m n) (union x y)

private
  leftB : (x y : Bool) → Le x (union x y)
  leftB false _ = tt
  leftB true _ = tt
  rightB : (x y : Bool) → Le y (union x y)
  rightB false y = reflB y
  rightB true false = tt
  rightB true true = tt
  bounds : (x y z : Bool) → Le x z → Le y z → Le (union x y) z
  bounds false _ _ p q = q
  bounds true _ _ p q = p

left : (m n : Mask Γ) → m ⊆ join m n
left nil nil = tt
left (mark m x) (mark n y) = left m n , leftB x y

right : (m n : Mask Γ) → n ⊆ join m n
right nil nil = tt
right (mark m x) (mark n y) = right m n , rightB x y

merge : (m n t : Mask Γ) → m ⊆ t → n ⊆ t → join m n ⊆ t
merge nil nil nil _ _ = tt
merge (mark m x) (mark n y) (mark t z) (p , a) (q , b) = merge m n t p q , bounds x y z a b

under : {m n : Mask Γ} → m ⊆ n → mark {a = a} m true ⊆ mark n true
under p = p , tt

bind : (m : Mask (Γ L.▻ a)) (n : Mask Γ) → prefix m ⊆ n → m ⊆ mark n true
bind (mark _ false) _ p = p , tt
bind (mark _ true) _ p = p , tt

one : L.Var Γ a → Mask Γ
one (L.vz {Γ}) = mark (empty Γ) true
one (L.vs v) = mark (one v) false

-- Use is syntactic. A key inside an ascription and an argument discarded
-- by evaluation count for admission, even when normal readback omits them.
mutual
  usedF : FormCode Γ a → Mask Γ
  usedF {Γ} nameC = empty Γ
  usedF (replyC k) = usedE k
  usedF (piC A B) = join (usedF A) (prefix (usedF B))
  usedF (sigmaC A B) = join (usedF A) (prefix (usedF B))

  usedE : ExprCode Γ a → Mask Γ
  usedE (varC v) = one v
  usedE (lamC A t) = join (usedF A) (prefix (usedE t))
  usedE (appC f x) = join (usedE f) (usedE x)
  usedE (pairC B x y) = join (prefix (usedF B)) (join (usedE x) (usedE y))
  usedE (firstC t) = usedE t
  usedE (secondC t) = usedE t
  usedE (asC t F) = join (usedE t) (usedF F)
