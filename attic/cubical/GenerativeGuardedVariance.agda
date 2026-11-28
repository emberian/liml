{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedVariance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc)
open import Cubical.Data.List.Base using (List; _∷_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeGuardedFamily as Source
import GenerativeGuardedFamilyMeaning as Meaning

module Over {ℓ} (sig : Source.Signature) (Operand : Type ℓ) where
  module S = Source.Language sig

  -- The family stays in source syntax. Each side realizes its operands
  -- against its own provider, cuts, paid subjects and value carriers.
  record Frame (Ω : List S.Sort) : Type (ℓ-suc ℓ) where
    constructor frame
    field
      Cut Paid : Type ℓ
      table : Meaning.Over.Registry sig Cut Paid
      cut : Cut
      realize : Operand → Paid
      values : Meaning.Over.At.Values sig Cut Paid table Ω
    module Base = Meaning.Over sig Cut Paid
    module W = Base.At table
    open Base.Registry table

    At : S.Family Operand Ω → Type ℓ
    At f = W.Holds (S.map-family realize f) cut values

    Grant : S.Method → Operand → Type ℓ
    Grant m p = Permit cut m (realize p)

    observe : (m : S.Method) (p : Operand) → Grant m p → Carrier (S.result m)
    observe m p = read cut m (realize p)

  open Frame

  child : ∀ {Ω} (x : Frame Ω) (m : S.Method) (p : Operand) →
    Grant x m p → Frame (S.result m ∷ Ω)
  child x m p g = frame (Cut x) (Paid x) (table x) (cut x) (realize x) (observe x m p g , values x)

  -- A path between these triples identifies the carrier together with
  -- the two actual observed endpoints. This transports arbitrary
  -- equality proofs, including nontrivial loops in higher carriers.
  Endpoints : Type (ℓ-suc ℓ)
  Endpoints = Σ[ A ∈ Type ℓ ] A × A

  equation : Endpoints → Type ℓ
  equation (_ , u , v) = u ≡ v

  endpoints : ∀ {Ω a} → S.Index Ω a → S.Index Ω a → Frame Ω → Endpoints
  endpoints {a = a} u v x =
    Meaning.Over.Registry.Carrier (table x) a , W.index x u (values x) , W.index x v (values x)

  Residual : ∀ {Ω} → S.Family Operand Ω → Frame Ω → Frame Ω → Type (ℓ-suc ℓ)
  Residual S.one x y = Unit*
  Residual (S.same u v) x y = endpoints u v x ≡ endpoints u v y
  Residual (S.both a b) x y = Residual a x y × Residual b x y
  Residual (S.ask m p b) x y = (g : Grant x m p) →
    Σ[ h ∈ Grant y m p ] Residual b (child x m p g) (child y m p h)
  Residual (S.each m p b) x y = (h : Grant y m p) →
    Σ[ g ∈ Grant x m p ] Residual b (child x m p g) (child y m p h)

  run : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) → Residual f x y → At x f → At y f
  run S.one x y _ h = h
  run (S.same u v) x y r h = subst equation r h
  run (S.both a b) x y (r , s) (h , k) = run a x y r h , run b x y s k
  run (S.ask m p b) x y r (g , z) = h , run b (child x m p g) (child y m p h) (snd (r g)) z
    where h = fst (r g)
  run (S.each m p b) x y r f h = run b (child x m p g) (child y m p h) (snd (r h)) (f g)
    where g = fst (r h)

  identity : ∀ {Ω} (f : S.Family Operand Ω) (x : Frame Ω) → Residual f x x
  identity S.one _ = tt*
  identity (S.same _ _) _ = refl
  identity (S.both a b) x = identity a x , identity b x
  identity (S.ask m p b) x g = g , identity b (child x m p g)
  identity (S.each m p b) x g = g , identity b (child x m p g)

  -- The two matchings meet at precisely the grant that the first
  -- residual supplies (ask) or that the second requests (each).
  compose : ∀ {Ω} (f : S.Family Operand Ω) (x y z : Frame Ω) →
    Residual f x y → Residual f y z → Residual f x z
  compose S.one _ _ _ _ _ = tt*
  compose (S.same _ _) _ _ _ r s = r ∙ s
  compose (S.both a b) x y z (r , t) (s , u) = compose a x y z r s , compose b x y z t u
  compose (S.ask m p b) x y z r s g = k ,
    compose b (child x m p g) (child y m p h) (child z m p k) (snd (r g)) (snd (s h))
    where h = fst (r g)
          k = fst (s h)
  compose (S.each m p b) x y z r s k = g ,
    compose b (child x m p g) (child y m p h) (child z m p k) (snd (r h)) (snd (s k))
    where h = fst (s k)
          g = fst (r h)

  run-id : ∀ {Ω} (f : S.Family Operand Ω) (x : Frame Ω) (h : At x f) → run f x x (identity f x) h ≡ h
  run-id S.one _ _ = refl
  run-id (S.same _ _) _ h = substRefl {B = equation} h
  run-id (S.both a b) x (h , k) i = run-id a x h i , run-id b x k i
  run-id (S.ask m p b) x (g , h) i = g , run-id b (child x m p g) h i
  run-id (S.each m p b) x f i g = run-id b (child x m p g) (f g) i

  run-compose : ∀ {Ω} (f : S.Family Operand Ω) (x y z : Frame Ω)
    (r : Residual f x y) (s : Residual f y z) (h : At x f) →
    run f x z (compose f x y z r s) h ≡ run f y z s (run f x y r h)
  run-compose S.one _ _ _ _ _ _ = refl
  run-compose (S.same _ _) _ _ _ r s h = substComposite equation r s h
  run-compose (S.both a b) x y z (r , t) (s , u) (l , k) i =
    run-compose a x y z r s l i , run-compose b x y z t u k i
  run-compose (S.ask m p b) x y z r s (g , v) i = k ,
    run-compose b (child x m p g) (child y m p h) (child z m p k) (snd (r g)) (snd (s h)) v i
    where h = fst (r g)
          k = fst (s h)
  run-compose (S.each m p b) x y z r s v i k =
    run-compose b (child x m p g) (child y m p h) (child z m p k) (snd (r h)) (snd (s k)) (v g) i
    where h = fst (s k)
          g = fst (r h)

  left-unit : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) (r : Residual f x y) →
    compose f x x y (identity f x) r ≡ r
  left-unit S.one _ _ _ = refl
  left-unit (S.same _ _) _ _ r = sym (lUnit r)
  left-unit (S.both a b) x y (r , s) i = left-unit a x y r i , left-unit b x y s i
  left-unit (S.ask m p b) x y r i g = h , left-unit b (child x m p g) (child y m p h) (snd (r g)) i
    where h = fst (r g)
  left-unit (S.each m p b) x y r i h = g , left-unit b (child x m p g) (child y m p h) (snd (r h)) i
    where g = fst (r h)

  right-unit : ∀ {Ω} (f : S.Family Operand Ω) (x y : Frame Ω) (r : Residual f x y) →
    compose f x y y r (identity f y) ≡ r
  right-unit S.one _ _ _ = refl
  right-unit (S.same _ _) _ _ r = sym (rUnit r)
  right-unit (S.both a b) x y (r , s) i = right-unit a x y r i , right-unit b x y s i
  right-unit (S.ask m p b) x y r i g = h , right-unit b (child x m p g) (child y m p h) (snd (r g)) i
    where h = fst (r g)
  right-unit (S.each m p b) x y r i h = g , right-unit b (child x m p g) (child y m p h) (snd (r h)) i
    where g = fst (r h)

  associative : ∀ {Ω} (f : S.Family Operand Ω) (w x y z : Frame Ω)
    (r : Residual f w x) (s : Residual f x y) (t : Residual f y z) →
    compose f w y z (compose f w x y r s) t ≡ compose f w x z r (compose f x y z s t)
  associative S.one _ _ _ _ _ _ _ = refl
  associative (S.same _ _) _ _ _ _ r s t = sym (assoc r s t)
  associative (S.both a b) w x y z (r , r′) (s , s′) (t , t′) i =
    associative a w x y z r s t i , associative b w x y z r′ s′ t′ i
  associative (S.ask m p b) w x y z r s t i g = j ,
    associative b (child w m p g) (child x m p h) (child y m p k) (child z m p j)
      (snd (r g)) (snd (s h)) (snd (t k)) i
    where h = fst (r g)
          k = fst (s h)
          j = fst (t k)
  associative (S.each m p b) w x y z r s t i j = g ,
    associative b (child w m p g) (child x m p h) (child y m p k) (child z m p j)
      (snd (r h)) (snd (s k)) (snd (t j)) i
    where k = fst (t j)
          h = fst (s k)
          g = fst (r h)
