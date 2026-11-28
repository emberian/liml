{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaInfinitaryChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet→; isSet×)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isSet⊎)
open import Cubical.Relation.Nullary using (Discrete→isSet)
import Cubical.Data.W.Indexed as W
import PureLambdaSyntax as L
import PureLambdaDiscrete as F
import PureLambdaDenotation

-- A world has finitely many variable positions.  Their values can range
-- over arbitrary spaces; only the positions are discrete.
module Model {ℓ} (K T : Type ℓ) where
  module D = PureLambdaDenotation.Model K T

  World : Type ℓ
  World = Σ L.Ctx D.Env

  Name : World → (a : L.Ty) → D.Val a → Type ℓ
  Name (Γ , δ) a x = Σ[ v ∈ L.Var Γ a ] δ v ≡ x

  freshWorld : (w : World) (a : L.Ty) → D.Val a → World
  freshWorld (Γ , δ) a x = Γ L.▻ a , D.extend δ x

  -- Infinitary lambda codes branch over actual semantic arguments. Inside
  -- each branch the supplied argument occupies a fresh variable position.
  -- Even when the argument space is higher, a node's *label* is discrete.
  Index = World × L.Ty

  Intro : L.Ty → Type
  Intro L.key = ⊥
  Intro L.ticket = ⊥
  Intro (_ L.⇒ _) = Unit
  Intro (_ L.⊗ _) = Unit

  Shape : Index → Type
  Shape ((Γ , δ) , a) = L.Var Γ a ⊎ (L.Ty ⊎ (L.Ty ⊎ (L.Ty ⊎ Intro a)))

  pattern variable' v = inl v
  pattern apply' a = inr (inl a)
  pattern first' b = inr (inr (inl b))
  pattern second' a = inr (inr (inr (inl a)))
  pattern intro' i = inr (inr (inr (inr i)))

  introSet : ∀ a → isSet (Intro a)
  introSet L.key = isProp→isSet isProp⊥
  introSet L.ticket = isProp→isSet isProp⊥
  introSet (_ L.⇒ _) = isSetUnit
  introSet (_ L.⊗ _) = isSetUnit

  shapeSet : ∀ i → isSet (Shape i)
  shapeSet ((Γ , δ) , a) = isSet⊎ (Discrete→isSet F.varDiscrete)
    (isSet⊎ F.tySet (isSet⊎ F.tySet (isSet⊎ F.tySet (introSet a))))

  Pos : (i : Index) → Shape i → Type ℓ
  Pos i (variable' v) = Lift ⊥
  Pos i (apply' a) = Lift Bool
  Pos i (first' b) = Lift Unit
  Pos i (second' a) = Lift Unit
  Pos (w , L.key) (intro' ())
  Pos (w , L.ticket) (intro' ())
  Pos (w , a L.⊗ b) (intro' _) = Lift Bool
  Pos (w , a L.⇒ b) (intro' _) = D.Val a

  child : (i : Index) (s : Shape i) → Pos i s → Index
  child i (variable' v) (lift ())
  child (w , b) (apply' a) (lift false) = w , a L.⇒ b
  child (w , b) (apply' a) (lift true) = w , a
  child (w , a) (first' b) _ = w , a L.⊗ b
  child (w , b) (second' a) _ = w , a L.⊗ b
  child (w , L.key) (intro' ())
  child (w , L.ticket) (intro' ())
  child (w , a L.⊗ b) (intro' _) (lift false) = w , a
  child (w , a L.⊗ b) (intro' _) (lift true) = w , b
  child (w , a L.⇒ b) (intro' _) x = freshWorld w a x , b

  Code : World → L.Ty → Type ℓ
  Code w a = W.IW Shape Pos child (w , a)

  codeSet : ∀ w a → isSet (Code w a)
  codeSet w a = W.isOfHLevelSuc-IW 1 shapeSet (w , a)

  val : ∀ {w a} → Code w a → D.Val a
  val {w = Γ , δ} (W.node (variable' v) _) = δ v
  val (W.node (apply' _) k) = val (k (lift false)) (val (k (lift true)))
  val (W.node (first' _) k) = fst (val (k (lift tt)))
  val (W.node (second' _) k) = snd (val (k (lift tt)))
  val {a = L.key} (W.node (intro' ()) k)
  val {a = L.ticket} (W.node (intro' ()) k)
  val {a = _ L.⊗ _} (W.node (intro' _) k) = val (k (lift false)) , val (k (lift true))
  val {a = _ L.⇒ _} (W.node (intro' _) k) x = val (k x)

  Repr : World → (a : L.Ty) → D.Val a → Type ℓ
  Repr w a x = Σ[ c ∈ Code w a ] val c ≡ x

  named : ∀ {w a x} → Name w a x → Repr w a x
  named (v , p) = W.node (variable' v) (λ { (lift ()) }) , p

  applied : ∀ {w a b f x} → Repr w (a L.⇒ b) f → Repr w a x → Repr w b (f x)
  applied {a = a} (c , p) (d , q) =
    W.node (apply' a) (λ { (lift false) → c ; (lift true) → d }) , (λ i → p i (q i))

  proj₁ : ∀ {w a b x} → Repr w (a L.⊗ b) x → Repr w a (fst x)
  proj₁ {b = b} (c , p) = W.node (first' b) (λ _ → c) , cong fst p
  proj₂ : ∀ {w a b x} → Repr w (a L.⊗ b) x → Repr w b (snd x)
  proj₂ {a = a} (c , p) = W.node (second' a) (λ _ → c) , cong snd p

  paired : ∀ {w a b x y} → Repr w a x → Repr w b y → Repr w (a L.⊗ b) (x , y)
  paired (c , p) (d , q) =
    W.node (intro' tt) (λ { (lift false) → c ; (lift true) → d }) , (λ i → p i , q i)

  abstracted : ∀ {w a b f} →
    ((x : D.Val a) → Repr (freshWorld w a x) b (f x)) → Repr w (a L.⇒ b) f
  abstracted children = W.node (intro' tt) (λ x → fst (children x)) , funExt λ x → snd (children x)

