{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; equivΠCod; invEquiv; _∙ₑ_)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Sigma using (_×_; ΣPath≃PathΣ; Σ-cong-equiv-snd; Σ≡PropEquiv)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁)
import Cubical.Functions.Image as Image
import ReplyExperimentChartDescent as Descent
import InteractionDerivative as D

Event : ∀ {s d} → D.Edits s d → Type (ℓ-max s d)
Event E = Σ (D.State E) (D.Delta E)

Endpoints : ∀ {s d} → D.Edits s d → Type s
Endpoints E = D.State E × D.State E

-- Both displayed endpoints are fixed. Varying the result together with
-- its correctness path would erase the distinction between loop receipts.
Receipt : ∀ {s d} (E : D.Edits s d) → Endpoints E → Type (ℓ-max s d)
Receipt E (u , v) = fiber (D.apply E u) v

boundary : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e} →
  D.View A B → Event A → Endpoints B
boundary {A = A} F (x , u) = D.render F x , D.render F (D.apply A x u)

native : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e}
  (F : D.View A B) (x : Event A) → Receipt B (boundary F x)
native F (x , u) = D.derive F x u , D.exact F x u

endpoints-through : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e} →
  D.View A B → Endpoints A → Endpoints B
endpoints-through G (u , v) = D.render G u , D.render G v

through : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e}
  (G : D.View A B) (ports : Endpoints A) → Receipt A ports → Receipt B (endpoints-through G ports)
through G (u , v) (δ , path) = D.derive G u δ , D.exact G u δ ∙ cong (D.render G) path

private
  through-transport : ∀ {a d b e} {A : D.Edits a d} {B : D.Edits b e}
    (G : D.View A B) {u v : Endpoints A} (p : u ≡ v) (δ : Receipt A u) →
    through G v (subst (Receipt A) p δ) ≡ subst (Receipt B) (cong (endpoints-through G) p) (through G u δ)
  through-transport {A = A} {B = B} G p δ = sym (fromPathP {A = λ i → Receipt B (endpoints-through G (p i))}
    (λ i → through G (p i) (subst-filler (Receipt A) p δ i)))

-- Site can itself contain cut evidence, e.g. a completed play, a region
-- admission, or a warrant. Only its eligible events enter the cover.
module Compression {a d b e s k} {A : D.Edits a d} {B : D.Edits b e} (F : D.View A B)
  {Site : Type s} (event : Site → Event A) {Packet : Type k} (pack : Site → Packet)
  (covers : (z : Packet) → ∥ fiber pack z ∥₁)
  (ports : Packet → Endpoints B) (anchor : (i : Site) → boundary F (event i) ≡ ports (pack i)) where
  module Cover = Descent.Cover pack covers
  module R = Cover.For (λ z → Receipt B (ports z))
  module Screen = Cover.For (λ _ → D.State B)

  received : R.Local
  received i = subst (Receipt B) (anchor i) (native F (event i))

  Replay = fiber R.restrict received
  arrived = R.arrive received

  -- At a fixed packet compare the two proposed edits, then compare the
  -- original exactness paths over that equality of edits.
  Comparison : (z : Packet) → (i j : fiber pack z) → Type _
  Comparison z i j = let l = arrived z i ; r = arrived z j ; u , v = ports z in
    Σ[ p ∈ (fst l ≡ fst r) ] PathP (λ n → D.apply B u (p n) ≡ v) (snd l) (snd r)

  compare-set : ((z : Packet) → isSet (Receipt B (ports z))) →
    Replay ≃ ((z : Packet) (i j : fiber pack z) → Comparison z i j)
  compare-set sets = R.glue-set sets received ∙ₑ equivΠCod (λ z →
    equivΠCod (λ i → equivΠCod (λ j → invEquiv ΣPath≃PathΣ)))

  -- A groupoid of edits also compares the comparison paths around each
  -- triple of origins. This retains the chosen triangle fillers.
  compare-groupoid : ((z : Packet) → isGroupoid (Receipt B (ports z))) →
    Replay ≃ R.Triangles arrived
  compare-groupoid groups = R.glue-groupoid groups received

  receipt-sets : ((z : Packet) → isSet (D.Delta B (fst (ports z)))) →
    isGroupoid (D.State B) → (z : Packet) → isSet (Receipt B (ports z))
  receipt-sets sets group z = isSetΣ (sets z) (λ _ → group _ _)

  -- This observer applies the actual received delta. Its value factors
  -- through the packet, even if there is no section of the full receipt.
  displayed : Screen.Local
  displayed i = D.apply B (fst (ports (pack i))) (fst (received i))

  visible-replay : fiber Screen.restrict displayed
  visible-replay = (λ z → snd (ports z)) , funExt λ i → sym (snd (received i))

  same-output : (z : Packet) (i j : fiber pack z) →
    let result = λ (o : fiber pack z) → D.apply B (fst (ports z)) (fst (arrived z o)) in result i ≡ result j
  same-output z i j = snd (arrived z i) ∙ sym (snd (arrived z j))

  module Observer {q} (Q : Packet → Type q) (read : (z : Packet) → Receipt B (ports z) → Q z) where
    module O = Cover.For Q

    observe : Replay → fiber O.restrict (λ i → read (pack i) (received i))
    observe (decoder , matches) = (λ z → read z (decoder z)) ,
      funExt (λ i → cong (read (pack i)) (funExt⁻ matches i))

  -- An exact transferable derivative can be fed to another resident
  -- view. This reconstructs the composite's own exactness path.
  module Downstream {c f} {C : D.Edits c f} (G : D.View B C) where
    module Next = Cover.For (λ z → Receipt C (endpoints-through G (ports z)))

    composed : Next.Local
    composed i = subst (Receipt C) (cong (endpoints-through G) (anchor i)) (native (F D.then G) (event i))

    continues : Replay → fiber Next.restrict composed
    continues (decoder , matches) = (λ z → through G (ports z) (decoder z)) ,
      funExt λ i → cong (through G (ports (pack i))) (funExt⁻ matches i)
        ∙ through-transport G (anchor i) (native F (event i))

-- Form the receiving packet space from the events authorized at a cut
-- when raw packet values need not all be reachable. Keeping support in
-- the source lets different proofs for one event produce different packets.
module AtCut {a d b e h k} {A : D.Edits a d} {B : D.Edits b e} (F : D.View A B)
  (Support : Event A → Type h) {Word : Type k} (encode : Σ (Event A) Support → Word)
  (ports : Word → Endpoints B)
  (anchor : (z : Σ (Event A) Support) → boundary F (fst z) ≡ ports (encode z)) where
  Packet = Image.Image encode
  save = Image.restrictToImage encode

  module Eligible = Compression F fst save (Image.isSurjectionImageRestriction encode)
    (λ z → ports (fst z)) anchor

  -- Mere packet reachability adds no choices to its space of supported
  -- historical lifts. Each original support witness remains available.
  origins : (z : Packet) → fiber save z ≃ fiber encode (fst z)
  origins z = Σ-cong-equiv-snd λ i → invEquiv (Σ≡PropEquiv (Image.isPropIsInImage encode))

module Winding where
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
  open import Cubical.Data.Nat.Base using (ℕ; _+_)
  open import Cubical.Data.Nat.Properties using (isSetℕ; inj-m+)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.HITs.PropositionalTruncation.Base using (∣_∣₁)
  import Cubical.HITs.S1.Base as Circle

  Counter Clocked : D.Edits ℓ-zero ℓ-zero
  D.State Counter = ℕ
  D.Delta Counter _ = ℕ × ℤ
  D.apply Counter n (d , _) = n + d
  D.State Clocked = ℕ × Circle.S¹
  D.Delta Clocked _ = ℕ
  D.apply Clocked (n , x) d = n + d , x

  -- Both endpoints and the visible increment forget k. The correctness
  -- witness can still run a dependent clock all the way around the circle.
  view : D.View Counter Clocked
  D.render view n = n , Circle.base
  D.derive view _ (d , _) = d
  D.exact view n (d , k) i = n + d , Circle.intLoop k i

  module At (n d : ℕ) where
    event : ℤ → Event Counter
    event k = n , d , k

    ports : Endpoints Clocked
    ports = (n , Circle.base) , (n + d , Circle.base)

    Cert = Receipt Clocked ports

    full : ℤ → Cert
    full k = native view (event k)

    -- The numeric half of endpoint certification has exactly one inhabitant.
    Numeric = fiber (n +_) (n + d)

    numeric-contracts : isContr Numeric
    numeric-contracts = (d , refl) , λ { (e , h) →
      Σ≡Prop (λ j → isSetℕ (n + j) (n + d)) (sym (inj-m+ {m = n} h)) }

    split : Cert ≃ (Numeric × Circle.ΩS¹)
    split = isoToEquiv (iso
      (λ { (e , h) → (e , cong fst h) , cong snd h })
      (λ { ((e , h) , p) → e , λ i → h i , p i })
      (λ _ → refl) (λ _ → refl))

    clock-only : (Numeric × Circle.ΩS¹) ≃ Circle.ΩS¹
    clock-only = isoToEquiv (iso snd (fst numeric-contracts ,_) (λ _ → refl)
      (λ { (a , p) i → snd numeric-contracts a i , p }))

    classify : Cert ≃ ℤ
    classify = split ∙ₑ clock-only ∙ₑ isoToEquiv Circle.ΩS¹Isoℤ

    degree : Cert → ℤ
    degree z = fst classify z

    read-full : (k : ℤ) → degree (full k) ≡ k
    read-full = Circle.windingℤLoop

    -- An actual ticket initialized to zero executes the retained path.
    run-ticket : (k : ℤ) →
      subst Circle.helix (cong snd (snd (full k))) (pos 0) ≡ k
    run-ticket = read-full

    -- Any sufficient encoding, even one with nontrivial packet paths, must
    -- distinguish all signed windings at these fixed displayed endpoints.
    faithful : ∀ {q} {Packet : Type q} (pack : ℤ → Packet) (decode : Packet → Cert) →
      ((k : ℤ) → decode (pack k) ≡ full k) →
      ∀ {i j} → pack i ≡ pack j → i ≡ j
    faithful pack decode agrees {i} {j} eq = sym (read-full i)
      ∙ cong degree (sym (agrees i) ∙ cong decode eq ∙ agrees j) ∙ read-full j

    module One = Compression view event (λ _ → tt)
      (λ { tt → ∣ pos 0 , refl ∣₁ }) (λ _ → ports) (λ _ → refl)

    -- The compression of every run to one packet reconstructs both the
    -- final visible screen and the transmitted increment.
    surface : fiber One.Screen.restrict One.displayed
    surface = One.visible-replay

    increment : (k : ℤ) → D.derive view n (d , k) ≡ d
    increment _ = refl

    no-replay : One.Replay → ⊥
    no-replay (decode , eq) = 0≢1-ℤ (faithful (λ _ → tt) decode
      (λ k → funExt⁻ eq k ∙ substRefl {B = Receipt Clocked} (full k))
      {i = pos 0} {j = pos 1} refl)
