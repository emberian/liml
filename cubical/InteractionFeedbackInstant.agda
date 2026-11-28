{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFeedbackInstant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetRetract; isSetΠ; isPropΠ; isContrΠ; isContrRetract; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Equiv using (invEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; not; true≢false; false≢true; isSetBool; _≟_)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Relation.Nullary using (Dec; Discrete; Discrete→isSet; yes; no)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥) renaming (rec to absurd)
import LiteralOmniscience as Omni
open import ResidentProtocol using (Signature)
open import InteractionMachine using (Live; Wire; offer; react; attach; publish; route; rewire)

-- Every reply is available at either Boolean offer. Thus every finite
-- reply history names a reachable node, including histories never taken
-- during a particular run.
Bits : Signature ℓ-zero ℓ-zero ℓ-zero
Bits .Signature.World = Unit
Bits .Signature.Command _ = Bool
Bits .Signature.Answer _ _ = Bool
Bits .Signature.next _ _ _ = tt

Image = Live Bits tt
History = List Bool

look : Image → History → Bool
look m [] = offer m
look m (a ∷ h) = look (react m a) h

tabulate : (History → Bool) → Image
offer (tabulate g) = g []
react (tabulate g) a = tabulate (λ h → g (a ∷ h))

lookup-tabulate : (g : History → Bool) (h : History) → look (tabulate g) h ≡ g h
lookup-tabulate g [] = refl
lookup-tabulate g (a ∷ h) = lookup-tabulate (λ t → g (a ∷ t)) h

image-path : {m n : Image} → ((h : History) → look m h ≡ look n h) → m ≡ n
offer (image-path p i) = p [] i
react (image-path {m} {n} p i) a =
  image-path {react m a} {react n a} (λ h → p (a ∷ h)) i

image-set : isSet Image
image-set = isSetRetract look tabulate (λ m → image-path (lookup-tabulate (look m)))
                         (isSetΠ λ _ → isSetBool)

-- A residual gate may change at every reply. Its current publication
-- depends on the as-yet-unsolved offer at this same turn.
Gate = History → Bool → Bool

instant : Gate → Wire Bits Bits tt tt
publish (instant f) b = f [] b
route (instant f) _ a = a
rewire (instant f) _ a = instant (λ h → f (a ∷ h))

look-attached : (f : Gate) (m : Image) (h : History)
  → look (attach (instant f) m) h ≡ f h (look m h)
look-attached f m [] = refl
look-attached f m (a ∷ h) = look-attached (λ t → f (a ∷ t)) (react m a) h

Fixed : (Bool → Bool) → Type
Fixed f = Σ[ b ∈ Bool ] b ≡ f b

Solution : Gate → Type
Solution f = Σ[ m ∈ Image ] m ≡ attach (instant f) m

localize : {f : Gate} → Solution f → (h : History) → Fixed (f h)
localize {f} (m , p) h = look m h , cong (λ t → look t h) p ∙ look-attached f m h

assemble : {f : Gate} → ((h : History) → Fixed (f h)) → Solution f
assemble {f} s = m , image-path square
  where
  g = λ h → s h .fst
  m = tabulate g
  square : (h : History) → look m h ≡ look (attach (instant f) m) h
  square h = lookup-tabulate g h ∙ s h .snd
              ∙ cong (f h) (sym (lookup-tabulate g h)) ∙ sym (look-attached f m h)

-- A complete description of the solution space. Both inverses are paths
-- of proof-carrying values; the image path compares all reactive tails.
solution-space : (f : Gate) → Solution f ≃ ((h : History) → Fixed (f h))
solution-space f = isoToEquiv (iso localize assemble right left)
  where
  right : (s : (h : History) → Fixed (f h)) → localize (assemble s) ≡ s
  right s = funExt λ h → Σ≡Prop (λ b → isSetBool b (f h b))
                                 (lookup-tabulate (λ t → s t .fst) h)
  left : (s : Solution f) → assemble (localize s) ≡ s
  left (m , p) = Σ≡Prop (λ t → image-set t (attach (instant f) t))
                         (image-path (lookup-tabulate (look m)))

impossible-at : {f : Gate} (h : History) → (Fixed (f h) → ⊥) → Solution f → ⊥
impossible-at h reject s = reject (localize s h)

negation-has-no-solution : Solution (λ _ → not) → ⊥
negation-has-no-solution = impossible-at [] λ
  { (false , p) → false≢true p ; (true , p) → true≢false p }

-- Identity allows an independent observable choice at EVERY history.
identity-image : (History → Bool) → Solution (λ _ b → b)
identity-image g = assemble (λ h → g h , refl)

identity-space : Solution (λ _ b → b) ≃ (History → Bool)
identity-space = isoToEquiv (iso (λ s → look (s .fst)) identity-image
  (λ g → funExt (lookup-tabulate g))
  (λ { (m , p) → Σ≡Prop (λ t → image-set t (attach (instant (λ _ b → b)) t))
                         (image-path (lookup-tabulate (look m))) }))

identity-offer-apart : identity-image (λ _ → false) ≡ identity-image (λ _ → true) → ⊥
identity-offer-apart p = false≢true (cong (λ s → offer (s .fst)) p)

-- Cutting a solution at a screenshot preserves the equation for the
-- actual subnet left there; the gate consumes the same replies as its image.
module Capture where
  import InteractionMachine as Machine
  private module C = Machine.Cuts {S = Bits}

  next-solution : {f : Gate} (s : Solution f) (a : Bool)
    → Solution (λ h → f (a ∷ h))
  next-solution (m , p) a = react m a , cong (λ t → react t a) p

  remaining : {m : Image} → C.Prefix m → Gate → Gate
  remaining C.here f = f
  remaining (C.event a h) f = remaining h (λ t → f (a ∷ t))

  reopen : {f : Gate} (s : Solution f) (h : C.Prefix (s .fst))
    → C.resume h ≡ attach (instant (remaining h f)) (C.resume h)
  reopen s C.here = s .snd
  reopen s (C.event a h) = reopen (next-solution s a) h

-- A single port has just four truth tables. The positive cases retain the
-- selected bit and the equality witnessing its fixed-point equation.
data FixedShape (f : Bool → Bool) : Type₀ where
  noFixed   : (Fixed f → ⊥) → FixedShape f
  oneFixed  : isContr (Fixed f) → FixedShape f
  bothFixed : Fixed f ≃ Bool → FixedShape f

classifyFixed : (f : Bool → Bool) → FixedShape f
classifyFixed f = table (f false) (f true) refl refl
  where
  fixedPath : {u v : Fixed f} → u .fst ≡ v .fst → u ≡ v
  fixedPath = Σ≡Prop (λ b → isSetBool b (f b))

  table : (a b : Bool) → f false ≡ a → f true ≡ b → FixedShape f
  table false false pf pt = oneFixed ((false , sym pf) , λ where
    (false , p) → fixedPath refl
    (true  , p) → absurd (true≢false (p ∙ pt)))
  table false true pf pt = bothFixed (isoToEquiv (iso fst fillBack (λ { false → refl ; true → refl })
    (λ { (false , p) → fixedPath refl ; (true , p) → fixedPath refl })))
    where
    fillBack : Bool → Fixed f
    fillBack false = false , sym pf
    fillBack true  = true  , sym pt
  table true false pf pt = noFixed λ where
    (false , p) → false≢true (p ∙ pf)
    (true  , p) → true≢false (p ∙ pt)
  table true true pf pt = oneFixed ((true , sym pt) , λ where
    (false , p) → absurd (false≢true (p ∙ pf))
    (true  , p) → fixedPath refl)

-- At a chosen discrete index, replace just that component of a section.
-- Evaluation retracts this replacement even for dependent (higher) fibers.
module AtDiscrete {ℓ ℓ'} {I : Type ℓ} (eq : Discrete I) (A : I → Type ℓ') where
  override : ((i : I) → A i) → (i : I) → A i → (j : I) → A j
  override s i x j with eq i j
  ... | yes p = subst A p x
  ... | no  _ = s j

  here : (s : (i : I) → A i) (i : I) (x : A i) → override s i x i ≡ x
  here s i x with eq i i
  ... | yes p = cong (λ q → subst A q x) (Discrete→isSet eq i i p refl) ∙ substRefl {B = A} x
  ... | no np = absurd (np refl)

  contractAt : isContr ((i : I) → A i) → (i : I) → isContr (A i)
  contractAt c i = isContrRetract (override (fst c) i) (λ s → s i) (here (fst c) i) c

  uniqueSection≃uniqueFibers : isContr ((i : I) → A i) ≃ ((i : I) → isContr (A i))
  uniqueSection≃uniqueFibers = propBiimpl→Equiv isPropIsContr (isPropΠ (λ _ → isPropIsContr))
    contractAt isContrΠ

unique-at-every-history : (f : Gate) → isContr (Solution f)
  → (h : History) → isContr (Fixed (f h))
unique-at-every-history f unique = AtDiscrete.contractAt (discreteList _≟_)
  (λ h → Fixed (f h)) (isOfHLevelRespectEquiv 0 (solution-space f) unique)

unique-solution : (f : Gate) → ((h : History) → isContr (Fixed (f h))) → isContr (Solution f)
unique-solution f local = isOfHLevelRespectEquiv 0 (invEquiv (solution-space f)) (isContrΠ local)

-- The same omniscience principle used in the literal-normalization proof
-- appears when a gate is permitted to consult an unbounded reply history.
module GlobalDecision where
  private
    gate-for : Bool → Bool → Bool
    gate-for false _ = false
    gate-for true b = not b

    repeat-false : ℕ → History
    repeat-false zero = []
    repeat-false (suc n) = false ∷ repeat-false n

    size-repeat : (n : ℕ) → length (repeat-false n) ≡ n
    size-repeat zero = refl
    size-repeat (suc n) = cong suc (size-repeat n)

    fixed-means-zero : (b : Bool) → Fixed (gate-for b) → b ≡ false
    fixed-means-zero false _ = refl
    fixed-means-zero true (false , p) = absurd (false≢true p)
    fixed-means-zero true (true , p) = absurd (true≢false p)

  at-depth : (ℕ → Bool) → Gate
  at-depth seq h = gate-for (seq (length h))

  solution→zeros : (seq : ℕ → Bool) → Solution (at-depth seq) → seq ≡ Omni.all-false
  solution→zeros seq s = funExt λ n → sym (cong seq (size-repeat n))
    ∙ fixed-means-zero _ (localize s (repeat-false n))

  zeros→solution : (seq : ℕ → Bool) → seq ≡ Omni.all-false → Solution (at-depth seq)
  zeros→solution seq zero-seq = assemble λ h → false ,
    sym (cong (λ v → gate-for v false) (funExt⁻ zero-seq (length h)))

  solver→WLPO : ((f : Gate) → Dec (Solution f)) → Omni.SequenceWLPO
  solver→WLPO decide seq with decide (at-depth seq)
  ... | yes s = yes (solution→zeros seq s)
  ... | no reject = no (λ vanishes → reject (zeros→solution seq vanishes))
