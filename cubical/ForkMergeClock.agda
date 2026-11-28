{-# OPTIONS --cubical --safe --guardedness #-}
module ForkMergeClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; propBiimpl→Equiv; _∙ₑ_; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (Square→compPath; compPath→Square)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Int using (ℤ; _+_; discreteℤ; isSetℤ; +Comm; inj-z+)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as Tr
import ForkMerge
import ResidentProtocol as RP
import ReflectedWinding as W

-- A clocked command asks for a ticket in the reply type of its current
-- reflected key. On receipt, the program returns exactly that ticket.
Key = W.S.Key W.S.empty
Ticket : Key → Type₀
Ticket k = W.M.El (W.S.reply k) tt*

sig : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World sig = Key
RP.Signature.Command sig _ = Unit
RP.Signature.Answer sig k _ = Ticket k
RP.Signature.next sig k _ _ = k
module P = RP.Protocol sig

mark : Bool → Unit
mark _ = tt
module O = ForkMerge.Overlap mark mark
module J = O.Join (λ z → z) (λ z → z)
module Callbacks = J.Programs sig
Branch = Callbacks.Branch Ticket
module D = J.Data (λ _ → Branch)
open W.Closed using (origin; replay; carry-replay; turns; count-compose; count-replay; replay-compose)

ask : (k : Key) → Branch
ask k = k , P.call tt P.ret

-- Each fork has an old marker and a newly identified marker. Two seams
-- connect them. The first is stationary; the second runs the fork's clock.
cut : ℤ → O.Common → Key
cut n (inl _) = origin
cut n (inr _) = origin
cut n (push false i) = origin
cut n (push true i) = replay n i

callback : ℤ → O.Common → Branch
callback n z = ask (cut n z)

-- Every point of the common chart admits mere agreement, even for
-- incompatible clocks. A choice of comparison coherent along both seams
-- contains strictly more information than this entire pointwise assertion.
pointwise-compatible : (m n : ℤ) (z : O.Common)
  → Tr.∥ D.Agreement (callback m , callback n) z ∥₁
pointwise-compatible m n (inl _) = Tr.∣ refl ∣₁
pointwise-compatible m n (inr _) = Tr.∣ refl ∣₁
pointwise-compatible m n (push edge i) = isProp→PathP
  {B = λ j → Tr.∥ D.Agreement (callback m , callback n) (push edge j) ∥₁}
  (λ _ → Tr.isPropPropTrunc) Tr.∣ refl ∣₁ Tr.∣ refl ∣₁ i

Comparison = ask origin ≡ ask origin

route : ℤ → Comparison
route n = cong ask (replay n)

module Saved (kept : Comparison) (m n : ℤ) where
  archive : D.Archive
  archive = (callback m , callback n) , (λ _ → kept)

  Completion = fiber D.freeze archive

  -- Both marked programs already agree for arbitrary schedules. The old
  -- comparison can itself record an entire run, which must survive regraft.
  fresh-marker : D.Agreement (fst archive) (inr tt)
  fresh-marker = refl

  -- The stationary seam gives an identification kept ≡ fresh. Recording
  -- this identification along with fresh forms a contractible singleton.
  -- Its remaining fiber is the winding seam's full naturality square.
  Triangle = Σ[ mark ∈ singl kept ] Square kept (fst mark) (route m) (route n)

  split : D.Residual archive → Triangle
  split (new , seam) = (new tt , seam false) , seam true

  assemble : Triangle → D.Residual archive
  assemble ((h , anchor) , wind) = (λ _ → h) , λ { false → anchor ; true → wind }

  roundtrip : (d : D.Residual archive) → assemble (split d) ≡ d
  roundtrip (new , seam) i .fst u = new u
  roundtrip (new , seam) i .snd false = seam false
  roundtrip (new , seam) i .snd true = seam true

  squares : Completion ≃ Square kept kept (route m) (route n)
  squares = D.complete archive
    ∙ₑ isoToEquiv (iso split assemble (λ _ → refl) roundtrip)
    ∙ₑ Σ-contractFst {B = λ h → Square kept (fst h) (route m) (route n)} (isContrSingl kept)

  -- A change to the archived comparison cannot hide distinct windings.
  -- In the observed integer clock, conjugation cancels even when the
  -- stored comparison ranges over arbitrary paths of resident programs.
  windings : Completion → m ≡ n
  windings c = inj-z+ {z = k} (+Comm k m ∙ cong (_+ k) (sym (count-replay m))
    ∙ sym (count-compose (replay m) old-clock) ∙ cong turns commutes
    ∙ count-compose old-clock (replay n) ∙ cong (k +_) (count-replay n))
    where
    old-clock = cong fst kept
    k = turns old-clock
    commutes : replay m ∙ old-clock ≡ old-clock ∙ replay n
    commutes = Square→compPath (λ i j → fst (fst squares c i j))

-- For every archived signed run, equal schedules suffice too. The square
-- commutes by commutativity of the two signed clock routes in the key
-- syntax, and lifts along ask to a square of whole dependent programs.
signed-complete : (t m n : ℤ) → m ≡ n → Saved.Completion (route t) m n
signed-complete t m n p = subst (Saved.Completion (route t) m) p
  (invEq (Saved.squares (route t) m m) (λ i j → ask (square i j)))
  where
  square : Square (replay t) (replay t) (replay m) (replay m)
  square = compPath→Square (replay-compose m t ∙ cong replay (+Comm m t) ∙ sym (replay-compose t m))

signed-exists : (t m n : ℤ) → Tr.∥ Saved.Completion (route t) m n ∥₁ ≃ (m ≡ n)
signed-exists t m n = propBiimpl→Equiv Tr.isPropPropTrunc (isSetℤ m n)
  (Tr.rec (isSetℤ m n) (Saved.windings (route t) m n)) (λ p → Tr.∣ signed-complete t m n p ∣₁)

-- At an identity comparison even the positive reconstruction computes
-- directly on both seams, with the archived comparison preserved by refl.
archive = Saved.archive refl
Completion = Saved.Completion refl
fresh-marker = Saved.fresh-marker refl
completion-windings = Saved.windings refl

repair : ∀ {m n} → m ≡ n → D.Residual (archive m n)
repair path = (λ _ → refl) , (λ edge i j → callback (path j) (push edge i))

complete-equal : ∀ {m n} → m ≡ n → Completion m n
complete-equal {m} {n} same = D.merge (archive m n) (repair same) , refl

merge-decision : (m n : ℤ) → Dec (Completion m n)
merge-decision m n with discreteℤ m n
... | yes p = yes (complete-equal p)
... | no apart = no (λ c → apart (completion-windings m n c))

merge-exists : (m n : ℤ) → Tr.∥ Completion m n ∥₁ ≃ (m ≡ n)
merge-exists m n = propBiimpl→Equiv Tr.isPropPropTrunc (isSetℤ m n)
  (Tr.rec (isSetℤ m n) (completion-windings m n)) (λ p → Tr.∣ complete-equal p ∣₁)

-- This comparison is observable in the returned value of a complete play.
-- Reclocking the play along the winding seam translates its ticket by n.
Receipt : ℤ → O.Common → Type₀
Receipt n z = P.Play (snd (callback n z))

returned : (n z : ℤ) → P.value (snd (callback n (inr tt)))
  (subst (Receipt n) (push true) (z , tt*)) ≡ z + n
returned n z = sym (fromPathP (λ i → fst (subst-filler (Receipt n) (push true) (z , tt*) i)))
               ∙ carry-replay n z
