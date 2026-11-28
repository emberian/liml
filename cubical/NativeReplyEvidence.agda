{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyEvidence where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.List.Properties using (isOfHLevelList)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-fst; fiberProjEquiv; Σ≡Prop)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (just; nothing; map-Maybe)
open import ReplyUniverse
open import ReplyUniverseTyping using (Formed; readT; returnT; indexed; number; fetch; here; there; literal; plus)
import ReplyUniverseProtocol as R
import ReplyUniverseCodec as Wire
import ReplyUniverseGrowth as Growth
import ReplyUniverseCut as Cut
open import ReplyUniverseProjection using (member; Allowed)
open import Cubical.Data.Bool using (true; _≟_; isSetBool)

-- Each ground read shifts the lexical index of the natural that chose
-- the address. The candidate and its reason remain separate at both reads.
at : ℕ → Ty
at i = RGround (lit 13) (add (var i) (lit 3))

target : ℕ → Addr
target n = ground 13 (n + 3)

source = read RNat (read (at 0) (read (at 1) (yield (at 2) (var 0))))

formed : ∀ {Γ} → Formed Γ source
formed = readT number (readT (indexed literal (plus (fetch here) literal))
  (readT (indexed literal (plus (fetch (there here)) literal))
    (returnT (indexed literal (plus (fetch (there (there here))) literal)) (fetch here))))

triple : ℕ → ℕ → ℕ → Words
triple n v w = n ∷ v ∷ w ∷ []

finish : (n v w : ℕ) (vs : Words) → R.finish source vs (triple n v w) ≡ just (target n , w)
finish n v w vs = refl

source-words : Words
source-words = 4 ∷ 11 ∷ 0 ∷ 1 ∷ 13 ∷ 0 ∷ 2 ∷ 1 ∷ 3 ∷ 2 ∷ 7 ∷ 0 ∷ 0 ∷
  9 ∷ 1 ∷ 1 ∷ 13 ∷ 0 ∷ 1 ∷ 1 ∷ 3 ∷ 2 ∷ 7 ∷
  9 ∷ 1 ∷ 1 ∷ 13 ∷ 0 ∷ 0 ∷ 1 ∷ 3 ∷ 2 ∷ 7 ∷ 2 ∷ 1 ∷ 6 ∷ []

encoded : Wire.encode source [] ≡ source-words
encoded = refl

decoded : Wire.parse source-words ≡ just (source , [])
decoded = refl

module At {e : Level} (J : ℕ → ℕ → ℕ → Type e) where
  module M = R.Model J
  module C = M.C

  machine = M.run (formed {[]}) [] tt*
  Play = M.P.Play machine

  Inputs = Σ[ n ∈ ℕ ] (C.Entry (target n) × C.Entry (target n))

  supply : Inputs → Play
  supply (n , first , last) =
    tt* , (n , tt*) , (tt* , tt* , tt*) , first , (tt* , tt* , tt*) , last ,
      (tt* , tt* , tt*) , tt* , tt*

  inputs : Play → Inputs
  inputs (_ , (n , _) , _ , first , _ , last , _) = n , first , last

  execution : Inputs ≃ Play
  execution = isoToEquiv (iso supply inputs (λ _ → refl) (λ _ → refl))

  fields : (n : ℕ) (first last : C.Entry (target n)) →
    M.fields machine (supply (n , first , last)) ≡ triple n (fst first) (fst last)
  fields n first last = refl

  registers-after : (n : ℕ) (first last : C.Entry (target n)) →
    M.P.end machine (supply (n , first , last)) ≡ triple (fst last) (fst first) n
  registers-after n first last = refl

  -- Variable lookup weakens the dependent declaration across its binder.
  -- The return proof is path equal to the second supplied reason over the
  -- original address; erasing the returned word would lose this equation.
  returned : (n : ℕ) (first last : C.Entry (target n)) →
    M.P.value machine (supply (n , first , last)) ≡ (target n , last)
  returned n first (w , k) i = target n , w , substRefl {B = λ a → C.Evidence a w} k i

  private
    reasons : (n v w : ℕ) → M.Reasons machine (triple n v w) ≃
      (J 13 (n + 3) v × J 13 (n + 3) w)
    reasons n v w = isoToEquiv (iso read-pair write-pair (λ _ → refl) (λ _ → refl))
      where
        read-pair : M.Reasons machine (triple n v w) → J 13 (n + 3) v × J 13 (n + 3) w
        read-pair (_ , _ , _ , h , _ , k , _) = h , k
        write-pair : J 13 (n + 3) v × J 13 (n + 3) w → M.Reasons machine (triple n v w)
        write-pair (h , k) = tt* , tt* , (tt* , tt* , tt*) , h , (tt* , tt* , tt*) , k ,
          (tt* , tt* , tt*) , tt* , tt*

  -- Fixing the entire numeric receipt leaves the two actual proof choices
  -- at their ordered occurrences, with all their paths.
  word-evidence : (n v w : ℕ) → fiber (M.fields machine) (triple n v w)
    ≃ (J 13 (n + 3) v × J 13 (n + 3) w)
  word-evidence n v w = Σ-cong-equiv-fst {B = λ z → fst z ≡ triple n v w} (M.complete machine)
    ∙ₑ invEquiv (fiberProjEquiv Words (M.Reasons machine) (triple n v w))
    ∙ₑ reasons n v w

  word-pair : (n v : ℕ) → fiber (M.fields machine) (triple n v v)
    ≃ (J 13 (n + 3) v × J 13 (n + 3) v)
  word-pair n v = word-evidence n v v


  record-words : (n v w : ℕ) → (J 13 (n + 3) v × J 13 (n + 3) w) →
    fiber (M.fields machine) (triple n v w)
  record-words n v w (h , k) = supply (n , (v , h) , (w , k)) , refl

  read-recorded : (n v w : ℕ) (hk : J 13 (n + 3) v × J 13 (n + 3) w) →
    word-evidence n v w .fst (record-words n v w hk) ≡ hk
  read-recorded n v w (h , k) =
    cong (reasons n v w .fst)
      (substRefl {B = M.Reasons machine} {x = triple n v w} (M.keep machine (supply (n , (v , h) , (w , k)))))

  restore-receipt : (n v w : ℕ) (t : fiber (M.fields machine) (triple n v w)) →
    record-words n v w (word-evidence n v w .fst t) ≡ t
  restore-receipt n v w t =
    let eq = word-evidence n v w ; hk = eq .fst t
    in sym (retEq eq (record-words n v w hk)) ∙ cong (invEq eq) (read-recorded n v w hk) ∙ retEq eq t

  -- Every typed run above these words returns its own second ground proof.
  -- This includes runs given with a path to the saved word sequence.
  return-at-words : (n v w : ℕ) (t : fiber (M.fields machine) (triple n v w)) →
    M.P.value machine (fst t) ≡ (target n , w , snd (word-evidence n v w .fst t))
  return-at-words n v w t =
    let h , k = word-evidence n v w .fst t
    in sym (cong (λ s → M.P.value machine (fst s)) (restore-receipt n v w t))
       ∙ returned n (v , h) (w , k)

-- The general receipt-promotion algorithm really applies the same cut
-- change at both occurrences when the address and candidate coincide.
module Change {e f} {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f}
  (carry : ∀ r k v → J r k v → K r k v) where
  module Old = At J
  module New = At K
  module G = Growth.Along carry
  module E = G.Executions (formed {[]}) [] tt* tt*

  reindex : Old.Inputs → New.Inputs
  reindex (n , (v , h) , (w , k)) =
    n , (v , carry 13 (n + 3) v h) , (w , carry 13 (n + 3) w k)

  promote : (α : Old.Play) → E.promote α ≡ New.supply (reindex (Old.inputs α))
  promote α = retEq (G.New.receipts (formed {[]}) [] tt*) (New.supply (reindex (Old.inputs α)))

  promote-words : ∀ {xs} → fiber (Old.M.fields Old.machine) xs → fiber (New.M.fields New.machine) xs
  promote-words (α , eq) = E.promote α , E.keep-words α ∙ eq

  map-pair : (n v w : ℕ) → J 13 (n + 3) v × J 13 (n + 3) w → K 13 (n + 3) v × K 13 (n + 3) w
  map-pair n v w (h , k) = carry 13 (n + 3) v h , carry 13 (n + 3) w k

  private
    recorded : ∀ n v w hk → promote-words (Old.record-words n v w hk)
      ≡ New.record-words n v w (map-pair n v w hk)
    recorded n v w (h , k) = Σ≡Prop (λ α → isOfHLevelList 0 isSetℕ _ _)
      (promote (Old.supply (n , (v , h) , (w , k))))

  -- The square commutes for arbitrary receipts and arbitrary functions of
  -- evidence. In particular one shared label change acts diagonally on a
  -- repeated word. Equality of word lists is a proposition.
  natural : (n v w : ℕ) (t : fiber (Old.M.fields Old.machine) (triple n v w)) →
    New.word-evidence n v w .fst (promote-words t) ≡ map-pair n v w (Old.word-evidence n v w .fst t)
  natural n v w t =
    let hk = Old.word-evidence n v w .fst t
    in cong (λ s → New.word-evidence n v w .fst (promote-words s)) (sym (Old.restore-receipt n v w t))
       ∙ cong (New.word-evidence n v w .fst) (recorded n v w hk)
       ∙ New.read-recorded n v w (map-pair n v w hk)

-- Native ground admission is Boolean table membership. One table row
-- can supply both occurrences during replay. Revoking it before replay
-- invalidates the saved read as well as the newly presented candidate.
module Native (fs : List Fact) where
  module F = Cut.At (Allowed fs)
  module Check = F.Decide (λ r k v → member r k v fs ≟ true)
  module Typed = At (Allowed fs)

  -- Table membership is a proposition. Rechecking the same triple twice
  -- has exactly the evidence of one admitted row at this concrete cut.
  one-grant : (n v : ℕ) → fiber (F.M.fields Typed.machine) (triple n v v) ≃ Allowed fs 13 (n + 3) v
  one-grant n v = Typed.word-pair n v ∙ₑ isoToEquiv (iso fst (λ h → h , h) (λ _ → refl)
    (λ hk i → fst hk , isSetBool _ _ (fst hk) (snd hk) i))

  observe : Words → Cubical.Data.Maybe.Base.Maybe (Addr × ℕ)
  observe xs = map-Maybe (λ ρ → F.M.erase (F.M.P.value (F.M.run (formed {[]}) [] tt*) ρ))
    (Check.receive (formed {[]}) [] tt* xs)

module Fifty = Native (fact 13 50 88 ∷ [])
module FiftyTwo = Native (fact 13 52 88 ∷ [])
module Withdrawn = Native []

native-47 : Fifty.observe (triple 47 88 88) ≡ just (ground 13 50 , 88)
native-47 = refl

native-49 : FiftyTwo.observe (triple 49 88 88) ≡ just (ground 13 52 , 88)
native-49 = refl

wrong-origin : Fifty.observe (triple 49 88 88) ≡ nothing
wrong-origin = refl

revoked : Withdrawn.observe (triple 47 88 88) ≡ nothing
revoked = refl
