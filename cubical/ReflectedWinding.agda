{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedWinding where

open import Cubical.Foundations.Prelude hiding (Sub; empty; fill)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Int using (ℤ; pos; _+_; discreteℤ; inj-z+; 0≢1-ℤ; pos0+)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.S1.Base as Circle
import ReflectedCalculus

-- Conservativity applies to an arbitrary graph of named key changes,
-- including labels that themselves have higher paths. Freely generate
-- its path space, then exhibit it as a retract of the resident key type.
module Ground {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  data Clock : Type ℓ where
    node : Atom → Clock
    edge : (a b : Atom) → Edge a b → node a ≡ node b

  module S = ReflectedCalculus.Syntax Atom Edge
  module M = S.Model Clock (λ _ → Lift Unit) (λ _ q → q) node edge

  module In (Γ : S.Con) (γ : M.Env Γ) where
    embed : Clock → S.Key Γ
    embed (node a) = S.atom a
    embed (edge a b e i) = S.equate a b e i

    observe : S.Key Γ → Clock
    observe q = M.val-key q γ

    retract : (x : Clock) → observe (embed x) ≡ x
    retract (node a) = refl
    retract (edge a b e i) = refl

    -- A higher equality in the full syntax between ground paths
    -- yields an equality already in their original presentation.
    faithful : ∀ {x y} (p q : x ≡ y) → cong embed p ≡ cong embed q → p ≡ q
    faithful p q equality =
      transport (λ i → cong (λ x → retract x i) p ≡ cong (λ x → retract x i) q)
                (cong (cong observe) equality)

-- One clock name with one freely presented change of clock. The reply
-- family is the integer cover: following the generator advances one tick.
module S = ReflectedCalculus.Syntax Unit (λ _ _ → Unit)
module ClockModel (F : Circle.S¹ → Type₀) =
  S.Model Circle.S¹ F (λ _ q → q) (λ _ → Circle.base) (λ _ _ _ → Circle.loop)

module Routes (F : Circle.S¹ → Type₀) (Γ : S.Con) (γ : ClockModel.Env F Γ) where
  origin : S.Key Γ
  origin = S.atom tt

  turn : origin ≡ origin
  turn = S.equate tt tt tt

  embed : Circle.S¹ → S.Key Γ
  embed Circle.base = origin
  embed (Circle.loop i) = turn i

  observe : S.Key Γ → Circle.S¹
  observe q = ClockModel.val-key F q γ

  retract : (s : Circle.S¹) → observe (embed s) ≡ s
  retract Circle.base = refl
  retract (Circle.loop i) = refl

  recover : (p : Circle.ΩS¹) → cong observe (cong embed p) ≡ p
  recover p i j = retract (p j) i

  turns : origin ≡ origin → ℤ
  turns p = Circle.winding (cong observe p)

  replay : ℤ → origin ≡ origin
  replay n = cong embed (Circle.intLoop n)

  count-replay : (n : ℤ) → turns (replay n) ≡ n
  count-replay n = cong Circle.winding (recover (Circle.intLoop n))
                 ∙ Circle.windingℤLoop n

  -- The normal form is complete on the embedded clock sublanguage.
  replay-clock : (p : Circle.ΩS¹) → replay (turns (cong embed p)) ≡ cong embed p
  replay-clock p = cong replay (cong Circle.winding (recover p))
                  ∙ cong (cong embed) (Circle.decodeEncode Circle.base p)

  same-replay : {n m : ℤ} → replay n ≡ replay m → n ≡ m
  same-replay {n} {m} e = sym (count-replay n) ∙ cong turns e ∙ count-replay m

  clock-equality : (p q : Circle.ΩS¹) →
                   Dec (cong embed p ≡ cong embed q)
  clock-equality p q with discreteℤ (turns (cong embed p)) (turns (cong embed q))
  ... | yes e = yes (sym (replay-clock p) ∙ cong replay e ∙ replay-clock q)
  ... | no  d = no (λ e → d (cong turns e))

  count-compose : (p q : origin ≡ origin) → turns (p ∙ q) ≡ turns p + turns q
  count-compose p q = cong Circle.winding (cong-∙ observe p q)
                    ∙ Circle.winding-hom (cong observe p) (cong observe q)

  replay-compose : (n m : ℤ) → replay n ∙ replay m ≡ replay (n + m)
  replay-compose n m = sym (cong-∙ embed (Circle.intLoop n) (Circle.intLoop m))
                     ∙ cong (cong embed) (Circle.intLoop-hom n m)

module M = ClockModel Circle.helix
module At (Γ : S.Con) (γ : M.Env Γ) where
  open Routes Circle.helix Γ γ public

  -- The integer is observable by the resident's *reply* type. An
  -- interpreter transporting the old evidence 0 obtains precisely n.
  reply-count : S.reply origin ≡ S.reply origin → ℤ
  reply-count path = transport (λ i → M.El (path i) γ) (pos zero)

  read-replay : (n : ℤ) → reply-count (cong S.reply (replay n)) ≡ n
  read-replay = count-replay

  -- For a previously running resident start from its actual ticket z.
  -- This specifies the action on *all* warrants for policy x q = q
  -- and on all replies; both are the same integer cover in this model.
  carry : (p : origin ≡ origin) → ℤ → ℤ
  carry p = transport (λ i → M.El (S.reply (p i)) γ)

  carry-adds-turns : (p : origin ≡ origin) (z : ℤ) → carry p z ≡ z + turns p
  carry-adds-turns p z =
      sym (cong (carry p) (Circle.windingℤLoop z))
    ∙ sym (substComposite Circle.helix (Circle.intLoop z) (cong observe p) (pos zero))
    ∙ Circle.winding-hom (Circle.intLoop z) (cong observe p)
    ∙ cong (λ w → w + turns p) (Circle.windingℤLoop z)

  carry-replay : (n z : ℤ) → carry (replay n) z ≡ z + n
  carry-replay n z = carry-adds-turns (replay n) z ∙ cong (z +_) (count-replay n)

  fixed-implies-zero : (p : origin ≡ origin) (z : ℤ) → carry p z ≡ z → turns p ≡ pos zero
  fixed-implies-zero p z fixed = inj-z+ {z = z} (sym (carry-adds-turns p z) ∙ fixed)

  zero-fixes-all : (p : origin ≡ origin) → turns p ≡ pos zero → (z : ℤ) → carry p z ≡ z
  zero-fixes-all p count z = carry-adds-turns p z ∙ cong (z +_) count

  -- A clock-independent inhabitant would have to be fixed even by a
  -- single turn, whereas residents can carry tickets at a chosen cut.
  no-global-ticket : ((q : S.Key Γ) → M.El (S.reply q) γ) → ⊥
  no-global-ticket pick =
    0≢1-ℤ (sym (fixed-implies-zero one-turn (pick origin)
                    (fromPathP (λ i → pick (one-turn i))))
           ∙ count-replay (pos (suc zero)))
    where
    one-turn = replay (pos (suc zero))

  same-reply-path : {n m : ℤ} → cong S.reply (replay n) ≡ cong S.reply (replay m) →
                    n ≡ m
  same-reply-path {n} {m} e = sym (read-replay n) ∙ cong reply-count e ∙ read-replay m

  module Descent {k : Level} where
    Family : Type (ℓ-suc k)
    Family = (q : S.Key Γ) → M.El (S.reply q) γ → Type k

    invariant : (P : Family) (z n : ℤ) → P origin z ≡ P origin (z + n)
    invariant P z n =
      (λ i → P (p i) (subst-filler (λ q → M.El (S.reply q) γ) p z i))
      ∙ cong (P origin) (carry-replay n z)
      where p = replay n

    -- Characterize which local families can extend along the whole clock.
    -- The data include the identifications comparing the restriction to B.
    Extension : (ℤ → Type k) → Type (ℓ-suc k)
    Extension B = Σ[ P ∈ Family ] ((z : ℤ) → P origin z ≡ B z)

    extension-implies-constant : (B : ℤ → Type k) → Extension B →
                                 (z : ℤ) → B (pos zero) ≡ B z
    extension-implies-constant B (P , agrees) z =
      sym (agrees (pos zero)) ∙ invariant P (pos zero) z
      ∙ cong (P origin) (sym (pos0+ z)) ∙ agrees z

    constant-extends : (B : ℤ → Type k) → ((z : ℤ) → B (pos zero) ≡ B z) → Extension B
    constant-extends B constant = (λ _ _ → B (pos zero)) , constant

module Closed = At S.empty tt*

-- Grow the reply fiber by a whole indexed family. The fresh summand can
-- itself change with the clock. Both summands live in the actual reply
-- interpretation of the enlarged syntax model.
module Growth (Fresh : Circle.S¹ → Type₀) where
  enlarged : Circle.S¹ → Type₀
  enlarged x = Circle.helix x ⊎ Fresh x

  module G = ClockModel enlarged
  module In (Γ : S.Con) (γ : G.Env Γ) where
    open Routes enlarged Γ γ

    Old New After : S.Key Γ → Type₀
    Old q = Circle.helix (observe q)
    New q = Fresh (observe q)
    After q = G.El (S.reply q) γ

    module Predicates {k : Level} (B : After origin → Type k) where
      Extension : (V : S.Key Γ → Type₀) → (V origin → Type k) → Type (ℓ-suc k)
      Extension V b = Σ[ P ∈ ((q : S.Key Γ) → V q → Type k) ] ((v : V origin) → P origin v ≡ b v)

      -- The fresh obligation is exactly one square over the generator.
      -- If Fresh is constant then this square can be filled by refl for
      -- any fresh predicate. Twisted Fresh requires its own action.
      fresh-predicate : Fresh Circle.base → Type k
      fresh-predicate n = B (inr n)

      FreshSquare : Type (ℓ-suc k)
      FreshSquare = PathP (λ i → Fresh (Circle.loop i) → Type k)
                          fresh-predicate fresh-predicate

      fresh-square : Extension New fresh-predicate → FreshSquare
      fresh-square (Q , matches) =
        subst (λ f → PathP (λ i → Fresh (Circle.loop i) → Type k) f f)
              (funExt matches) (λ i → Q (turn i))

      fresh-extension : FreshSquare → Extension New fresh-predicate
      fresh-extension square = (λ q → along (observe q)) , (λ _ → refl)
        where
        along : (x : Circle.S¹) → Fresh x → Type k
        along Circle.base = fresh-predicate
        along (Circle.loop i) = square i

      Obligations : Type (ℓ-suc k)
      Obligations = ((z : ℤ) → B (inl (pos zero)) ≡ B (inl z)) × FreshSquare

      restrict : Extension After B → Obligations
      restrict (P , agrees) =
        old-orbit , fresh-square ((λ q n → P q (inr n)) , (λ n → agrees (inr n)))
        where
        old-orbit : (z : ℤ) → B (inl (pos zero)) ≡ B (inl z)
        old-orbit z =
          sym (agrees (inl (pos zero)))
          ∙ (λ i → P (replay z i) (inl (subst-filler Old (replay z) (pos zero) i)))
          ∙ cong (λ t → P origin (inl t)) (count-replay z)
          ∙ agrees (inl z)

      extend : Obligations → Extension After B
      extend (old , square) = P , compare
        where
        Q = fst (fresh-extension square)
        P : (q : S.Key Γ) → After q → Type k
        P q (inl _) = B (inl (pos zero))
        P q (inr n) = Q q n
        compare : (v : After origin) → P origin v ≡ B v
        compare (inl z) = old z
        compare (inr n) = snd (fresh-extension square) n

    -- For a clock-indexed *obligation*, retain an existing prover on the
    -- old summand. Filling the grown guard requires proof objects for the
    -- new cases at the cut and coherence of those proofs over one turn.
    module Witnesses {k : Level} (P : (x : Circle.S¹) → enlarged x → Type k) where
      OldSection : Type k
      OldSection = (q : S.Key Γ) (z : Old q) → P (observe q) (inl z)

      GrownSection : Type k
      GrownSection = (q : S.Key Γ) (v : After q) → P (observe q) v

      FreshProofs : Circle.S¹ → Type k
      FreshProofs x = (n : Fresh x) → P x (inr n)

      FreshEvidence : Type k
      FreshEvidence = Σ[ w ∈ FreshProofs Circle.base ]
                           PathP (λ i → FreshProofs (Circle.loop i)) w w

      obligations : GrownSection → OldSection × FreshEvidence
      obligations prove = (λ q z → prove q (inl z)) ,
                          (λ n → prove origin (inr n)) ,
                          (λ i n → prove (turn i) (inr n))

      fill : OldSection → FreshEvidence → GrownSection
      fill old fresh q (inl z) = old q z
      fill old (w , square) q (inr n) = at-clock (observe q) n
        where
        at-clock : (x : Circle.S¹) → FreshProofs x
        at-clock Circle.base = w
        at-clock (Circle.loop i) = square i

      preserves-old : (old : OldSection) (fresh : FreshEvidence) (q : S.Key Γ) (z : Old q) →
                      fill old fresh q (inl z) ≡ old q z
      preserves-old old fresh q z = refl

-- A fresh case can have a proof at every chosen presentation and still
-- resist coherent filling. The case stays fixed; its proof type winds.
module Unfillable where
  module U = Growth (λ _ → Unit)
  module Cut = U.In S.empty tt*

  obligation : (x : Circle.S¹) → U.enlarged x → Type₀
  obligation _ (inl _) = Unit
  obligation x (inr _) = Circle.helix x

  module W = Cut.Witnesses obligation

  cached : W.OldSection
  cached _ _ = tt

  at-cut : W.FreshProofs Circle.base
  at-cut _ = pos zero

  missing-square : W.FreshEvidence → ⊥
  missing-square (w , coherence) =
    0≢1-ℤ (sym (Closed.fixed-implies-zero Closed.turn (w tt)
                 (fromPathP (λ i → coherence i tt))))

  no-grown-section : W.GrownSection → ⊥
  no-grown-section prove = missing-square (snd (W.obligations prove))
