{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFoliationHandler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
import InteractionFoliationRecovery as Recovery
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary.Base using (¬_)
import ResidentProtocol as RP
import InteractionHandler as H
import Cubical.Data.Empty as Empty
open import InteractionMachine using (Live; offer; react; module Cuts)
open RP.Signature

module For {ℓ} {S T : RP.Signature ℓ ℓ ℓ} (A : H.Adapter S T) where
  module I = Cuts {S = S}
  module O = Cuts {S = T}
  module R = H.Run A
  module P = RP.Protocol T
  open H.Adapter A using (Memory; expose; resolve)

  -- A round contains the first actual native answer and the complete
  -- adaptive play of the resolution it selected. A partial repair is a
  -- native prefix too, but cannot yet start the next source round.
  module At {s t} (m : Live S s) (w : Memory s t) where
    First = Answer T t (expose w (offer m))
    Play : First → Type ℓ
    Play b = P.Play (resolve w (offer m) b)

    answer : (b : First) → Play b → Answer S s (offer m)
    answer b ρ = fst (P.value (resolve w (offer m) b) ρ)

    target : (b : First) → Play b → World T
    target b ρ = P.end (resolve w (offer m) b) ρ

    memory : (b : First) (ρ : Play b) → Memory (next S s (offer m) (answer b ρ)) (target b ρ)
    memory b ρ = snd (P.value (resolve w (offer m) b) ρ)

    receipt : (b : First) → Play b → O.Prefix (R.mount m w)
    receipt b ρ = O.event b (R.Resolve.receipt m w b ρ)

    finish : (b : First) (ρ : Play b) →
      (O.cut (receipt b ρ) , O.resume (receipt b ρ)) ≡
      (target b ρ , R.mount (react m (answer b ρ)) (memory b ρ))
    finish = R.Resolve.repaired m w

  data Batch {s t} (m : Live S s) (w : Memory s t) : Type ℓ where
    stop : Batch m w
    round : (b : At.First m w) (ρ : At.Play m w b) →
      Batch (react m (At.answer m w b ρ)) (At.memory m w b ρ) → Batch m w

  source : ∀ {s t} {m : Live S s} {w : Memory s t} → Batch m w → I.Prefix m
  source stop = I.here
  source {m = m} {w} (round b ρ rest) = I.event (At.answer m w b ρ) (source rest)

  Address = Σ (World T) (Live T)
  Hist : Address → Type ℓ
  Hist z = O.Prefix (snd z)

  endpoint : ∀ {z} → Hist z → Address
  endpoint p = O.cut p , O.resume p

  -- Receipt completion identifies both the current destination and the next
  -- resident; the latter is needed even when consecutive offers coincide.
  graft : ∀ {z y} (front : Hist z) → endpoint front ≡ y → Hist y → Hist z
  graft front e p = O.append front (subst Hist (sym e) p)

  graft-end : ∀ {z y} (front : Hist z) (e : endpoint front ≡ y) (p : Hist y) →
    endpoint (graft front e p) ≡ endpoint p
  graft-end front e p = O.recapture front (subst Hist (sym e) p)
    ∙ (λ i → endpoint {z = e i} (subst-filler Hist (sym e) p (~ i)))

  expand : ∀ {s t} {m : Live S s} {w : Memory s t} → Batch m w → O.Prefix (R.mount m w)
  expand stop = O.here
  expand {m = m} {w} (round b ρ rest) = graft (At.receipt m w b ρ) (At.finish m w b ρ) (expand rest)

  last-world : ∀ {s t} {m : Live S s} {w : Memory s t} → Batch m w → World T
  last-world {t = t} stop = t
  last-world (round b ρ rest) = last-world rest

  last-memory : ∀ {s t} {m : Live S s} {w : Memory s t} (bs : Batch m w) →
    Memory (I.cut (source bs)) (last-world bs)
  last-memory {w = w} stop = w
  last-memory (round b ρ rest) = last-memory rest

  reopens : ∀ {s t} {m : Live S s} {w : Memory s t} (bs : Batch m w) →
    endpoint (expand bs) ≡ (last-world bs , R.mount (I.resume (source bs)) (last-memory bs))
  reopens stop = refl
  reopens {m = m} {w} (round b ρ rest) =
    graft-end (At.receipt m w b ρ) (At.finish m w b ρ) (expand rest) ∙ reopens rest

  private
    append-empty : ∀ {z} (front : Hist z) → O.append front O.here ≡ front
    append-empty O.here = refl
    append-empty (O.event a p) = cong (O.event a) (append-empty p)

  only-round : ∀ {s t} (m : Live S s) (w : Memory s t) (b : At.First m w) (ρ : At.Play m w b) →
    expand (round b ρ stop) ≡ At.receipt m w b ρ
  only-round m w b ρ = cong (O.append front) empty-back ∙ append-empty front
    where
    front = At.receipt m w b ρ
    line = At.finish m w b ρ
    empty-back : subst Hist (sym line) O.here ≡ O.here
    empty-back = fromPathP (λ i → O.here {m = snd (line (~ i))})

  native-report : ∀ {β s t} {B : Type β} {m : Live S s} {w : Memory s t} →
    (O.Prefix (R.mount m w) → B) → Batch m w → B
  native-report print bs = print (expand bs)

  -- A decoder can reconstruct a value at the source cut reached by this
  -- particular adaptive receipt. The stored payload is shared by everyone
  -- in its report fiber. The reporting path transports it before decoding.
  module Policy {β p f s t} (m : Live S s) (w : Memory s t) {B : Type β}
    (report : Batch m w → B) (Packed : B → Type p) (Fine : I.Prefix m → Type f)
    (decode : (bs : Batch m w) → Packed (report bs) → Fine (source bs)) where

    module Debt = Recovery.Along report Packed (λ bs → Fine (source bs)) decode

    Commutes : ((h : I.Prefix m) → Fine h) → ((r : B) → Packed r) → Type _
    Commutes saved reply = (bs : Batch m w) → decode bs (reply (report bs)) ≡ saved (source bs)

    descent : (saved : (h : I.Prefix m) → Fine h) →
      (Σ[ reply ∈ ((r : B) → Packed r) ] Commutes saved reply) ≃
      ((r : B) → Debt.Payment (λ bs → saved (source bs)) r)
    descent saved = Σ-cong-equiv-snd (λ reply → funExtEquiv) ∙ₑ Debt.exact (λ bs → saved (source bs))

-- Inherited replies need one native event. A fresh case asks a donor and
-- needs two. Both can implement exactly the same source reply, while a
-- destination policy may depend on whether the donor was consulted.
module Growth {ℓ} (S : RP.Signature ℓ ℓ ℓ)
  (New : (s : World S) → Command S s → Type ℓ)
  (Ground : (s : World S) (o : Command S s) → New s o → Answer S s o → Type ℓ) where
  module G = H.Growth S New Ground
  module F = For G.adapt

  long : ∀ {t} {m : Live G.expanded t} → F.O.Prefix m → Bool
  long F.O.here = false
  long (F.O.event a F.O.here) = false
  long (F.O.event a (F.O.event b h)) = true

  module At {s} (m : Live S s) (n : New s (offer m)) (a : Answer S s (offer m))
            (paid : Ground s (offer m) n a) where
    inherited donor : F.Batch m G.current
    inherited = F.round (inl a) tt* F.stop
    donor = F.round (inr n) ((a , paid) , tt*) F.stop

    same-source : F.source inherited ≡ F.source donor
    same-source = refl

    screen : F.Batch m G.current → Bool
    screen = F.native-report long

    one-event : screen inherited ≡ false
    one-event = cong long (F.only-round m G.current (inl a) tt*)

    consulted : screen donor ≡ true
    consulted = cong long (F.only-round m G.current (inr n) ((a , paid) , tt*))

    native-distinct : ¬ (F.expand inherited ≡ F.expand donor)
    native-distinct e = false≢true (sym one-event ∙ cong long e ∙ consulted)

    no-source-report : (decide : F.I.Prefix m → Bool) →
      ¬ ((bs : F.Batch m G.current) → screen bs ≡ decide (F.source bs))
    no-source-report decide agrees = false≢true
      (sym one-event ∙ agrees inherited ∙ cong decide same-source ∙ sym (agrees donor) ∙ consulted)

  -- Store only the first outward reply. Each inherited reporting fiber
  -- pays the old source policy. A single newborn report can now receive
  -- incompatible settlements, even though both have authentic donor proofs.
  module FirstReply {s} (m : Live S s) (mark : Answer S s (offer m) → Bool) where
    Brief = Maybe (Answer S s (offer m) ⊎ New s (offer m))

    first : F.O.Prefix (G.view m) → Brief
    first F.O.here = nothing
    first (F.O.event b _) = just b

    report : F.Batch m G.current → Brief
    report = F.native-report first

    saved : F.I.Prefix m → Bool
    saved F.I.here = false
    saved (F.I.event a _) = mark a

    module Check = F.Policy m G.current report (λ _ → Bool) (λ _ → Bool) (λ _ y → y)
    Owes = Check.Debt.Payment (λ bs → saved (F.source bs))

    private
      is-old : Brief → Bool
      is-old (just (inl _)) = true
      is-old _ = false
      read-old : Brief → Bool
      read-old (just (inl a)) = mark a
      read-old _ = false

      old-agrees : (bs : F.Batch m G.current) (a : Answer S s (offer m)) →
        report bs ≡ just (inl a) → mark a ≡ saved (F.source bs)
      old-agrees F.stop a p = Empty.rec (false≢true (cong is-old p))
      old-agrees (F.round (inl b) ρ rest) a p = sym (cong read-old p)
      old-agrees (F.round (inr n) ρ rest) a p = Empty.rec (false≢true (cong is-old p))

    pays-old : (a : Answer S s (offer m)) → Owes (just (inl a))
    pays-old a = mark a , λ { (bs , p) → transportRefl (mark a) ∙ old-agrees bs a p }

    unpaid-new : (n : New s (offer m)) (a b : Answer S s (offer m)) →
      Ground s (offer m) n a → Ground s (offer m) n b → ¬ (mark a ≡ mark b) → ¬ (Owes (just (inr n)))
    unpaid-new n a b fa fb apart (value , compatible) = apart
      (sym (compatible (F.round (inr n) ((a , fa) , tt*) F.stop , refl)) ∙
            compatible (F.round (inr n) ((b , fb) , tt*) F.stop , refl))
