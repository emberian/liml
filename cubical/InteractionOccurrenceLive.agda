{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionOccurrenceLive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (Discrete; yes; ¬_)
open import InteractionMachine using (Live; offer; react)
import ResidentProtocol as RP
import InteractionOccurrence as Occ

-- A clock/cut may have nontrivial paths. Each event is admissible at every
-- offer; its successor cut may depend on both the current cut and the offer.
module For {ℓ} (E : Type ℓ) (eq : Discrete E) (W : Type ℓ)
    (Cmd : W → Type ℓ) (advance : (w : W) → Cmd w → E → W) where

  S : RP.Signature ℓ ℓ ℓ
  RP.Signature.World S = W
  RP.Signature.Command S = Cmd
  RP.Signature.Answer S _ _ = E
  RP.Signature.next S = advance

  Shot = Σ W (Live S)
  View = Σ W Cmd

  step : Shot → E → Shot
  step (w , m) a = advance w (offer m) a , react m a

  view : Shot → View
  view (w , m) = w , offer m

  module Surface = Occ.For E eq Shot step View view
  module Full = Occ.For E eq Shot step Shot (λ m → m)

  module Cut = InteractionMachine.Cuts {S = S}

  capture : (x : Shot) → List E → Cut.Prefix (snd x)
  capture x [] = Cut.here
  capture x (a ∷ xs) = Cut.event a (capture (step x a) xs)

  inputs : ∀ {w} {m : Live S w} → Cut.Prefix m → List E
  inputs Cut.here = []
  inputs (Cut.event a h) = a ∷ inputs h

  prefixes : (x : Shot) → Iso (List E) (Cut.Prefix (snd x))
  prefixes x = iso (capture x) inputs (recover x) (roundtrip x)
    where
    recover : ∀ x (h : Cut.Prefix (snd x)) → capture x (inputs h) ≡ h
    recover x Cut.here = refl
    recover x (Cut.event a h) = cong (Cut.event a) (recover (step x a) h)

    roundtrip : ∀ x xs → inputs (capture x xs) ≡ xs
    roundtrip x [] = refl
    roundtrip x (a ∷ xs) = cong (a ∷_) (roundtrip (step x a) xs)

  reopen : ∀ {w} {m : Live S w} → Cut.Prefix m → Shot
  reopen h = Cut.cut h , Cut.resume h

  reopen-run : ∀ x xs → reopen (capture x xs) ≡ Full.run x xs
  reopen-run x [] = refl
  reopen-run x (a ∷ xs) = reopen-run (step x a) xs

  -- A path at the tail has to lie over the path produced by the *same*
  -- reaction at every intermediate cut along the path at the head.
  record Displayed (x y : Shot) (p : fst x ≡ fst y) : Type ℓ where
    coinductive
    field
      match : PathP (λ i → Cmd (p i)) (offer (snd x)) (offer (snd y))
      after : (a : E) → Displayed (step x a) (step y a)
                    (λ i → advance (p i) (match i) a)
  open Displayed

  tails : ∀ {x y p} → Displayed x y p →
    PathP (λ i → Live S (p i)) (snd x) (snd y)
  offer (tails d i) = match d i
  react (tails d i) a = tails (after d a) i

  Witness : Shot → Shot → Type ℓ
  Witness x y = Σ[ p ∈ fst x ≡ fst y ] Displayed x y p

  realize : ∀ {x y} → Witness x y → x ≡ y
  realize (p , d) i = p i , tails d i

  displayed : ∀ {x y} (q : x ≡ y) → Displayed x y (cong fst q)
  match (displayed q) i = offer (snd (q i))
  after (displayed q) a = displayed (λ i → step (q i) a)

  witness : ∀ {x y} → x ≡ y → Witness x y
  witness q = cong fst q , displayed q

  -- Coinduction also compares the comparison proofs. Neither direction
  -- truncates the path or identifies different choices of cut symmetry.
  realize-witness : ∀ {x y} (q : x ≡ y) → realize (witness q) ≡ q
  fst (realize-witness q j i) = fst (q i)
  offer (snd (realize-witness q j i)) = offer (snd (q i))
  react (snd (realize-witness q j i)) a =
    snd (realize-witness (λ k → step (q k) a) j i)

  displayed-realize : ∀ {x y p} (d : Displayed x y p) →
    displayed (realize (p , d)) ≡ d
  match (displayed-realize d j) = match d
  after (displayed-realize d j) a = displayed-realize (after d a) j

  screenshot-paths : ∀ x y → Iso (Witness x y) (x ≡ y)
  screenshot-paths x y = iso realize witness realize-witness
    (λ { (p , d) j → p , displayed-realize d j })

  -- Exactly which reachable adjacent repetitions can be removed while
  -- preserving an actual living screenshot, for arbitrary higher cuts.
  Splice : Shot → Type ℓ
  Splice x = (past : List E) (a : E) →
    let y = step (Full.run x past) a in Witness (step y a) y

  splice-sound : ∀ x → Splice x → Full.Sound x
  splice-sound x h = Full.sufficient x
    (λ past a suffix → cong (λ y → Full.run y suffix) (realize (h past a)))

  splice-necessary : ∀ x → Full.Sound x → Splice x
  splice-necessary x h past a = witness (Full.necessary x h past a [])

  compressed-capture : ∀ x → Splice x → ∀ xs →
    reopen (capture x (Full.compress xs)) ≡ reopen (capture x xs)
  compressed-capture x h xs =
    reopen-run x (Full.compress xs) ∙ splice-sound x h xs ∙ sym (reopen-run x xs)

  -- This condition states exactly the local lifting operation used below:
  -- change the base path of an offer comparison to a prescribed cut path.
  Align : Type ℓ
  Align = (x y : Shot) → view x ≡ view y → (p : fst x ≡ fst y) →
    PathP (λ i → Cmd (p i)) (offer (snd x)) (offer (snd y))

  set-align : isSet W → Align
  set-align setW x y q p = subst
    (λ r → PathP (λ i → Cmd (r i)) (offer (snd x)) (offer (snd y)))
    (setW _ _ (cong fst q) p) (λ i → snd (q i))

  align-future : Align → ∀ {x y} → Surface.Future x y →
    (p : fst x ≡ fst y) → Displayed x y p
  match (align-future align {x} {y} h p) = align x y (h []) p
  after (align-future align {x} {y} h p) a =
    align-future align (λ xs → h (a ∷ xs))
      (λ i → advance (p i) (align x y (h []) p i) a)

  future-path : Align → ∀ {x y} → Surface.Future x y → x ≡ y
  future-path align h = realize (cong fst (h []) , align-future align h _)

  preserve-screenshot : Align → ∀ x → Surface.Sound x → Full.Sound x
  preserve-screenshot align x h = splice-sound x λ past a →
    witness (future-path align (Surface.necessary x h past a))

  visible : ∀ x → Full.Sound x → Surface.Sound x
  visible x h xs = cong view (h xs)

-- Even higher cuts allow reconstruction if the offer type is constant.
module Constant {ℓ} (E : Type ℓ) (eq : Discrete E) (W Cmd : Type ℓ)
    (advance : W → Cmd → E → W) where
  module M = For E eq W (λ _ → Cmd) advance
  align : M.Align
  align x y q p i = snd (q i)

-- At a higher cut, a new symmetry of the world may conceal each offer
-- separately. A path of residents has to respect the successor clock too.
module HigherCut where
  open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; true≢false)
  open import Cubical.Data.Unit.Base using (Unit*; tt*)
  open import Cubical.Foundations.Univalence using (ua; uaβ)

  E = Unit* {ℓ = ℓ-suc ℓ-zero}

  eq : Discrete E
  eq x y = yes refl

  module M = For E eq Type₀ (λ X → Lift {j = ℓ-suc ℓ-zero} X) (λ _ _ _ → Bool)

  flip : Bool → Live M.S Bool
  offer (flip b) = lift b
  react (flip b) _ = flip (not b)

  shot : Bool → M.Shot
  shot b = Bool , flip b

  swap : M.view (shot false) ≡ M.view (shot true)
  swap i = ua notEquiv i , lift (point i)
    where
    point : PathP (λ i → ua notEquiv i) false true
    point = toPathP (uaβ notEquiv false)

  head : ∀ b c → M.view (shot b) ≡ M.view (shot c)
  head false false = refl
  head false true = swap
  head true false = sym swap
  head true true = refl

  future : ∀ b c → M.Surface.Future (shot b) (shot c)
  future b c [] = head b c
  future b c (a ∷ xs) = future (not b) (not c) xs

  distinct : ¬ (shot false ≡ shot true)
  distinct p = true≢false (λ i → lower (offer (react (snd (p i)) tt*)))

  stable : ∀ b → M.Surface.Stable (shot b)
  stable b [] a = future (not (not b)) (not b)
  stable b (a ∷ past) e = stable (not b) past e

  surface-compression : M.Surface.Sound (shot false)
  surface-compression = M.Surface.sufficient (shot false) (stable false)

  no-screenshot-compression : ¬ M.Full.Sound (shot false)
  no-screenshot-compression h = distinct (M.Full.necessary (shot false) h [] tt* [])
