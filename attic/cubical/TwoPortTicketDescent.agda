{-# OPTIONS --cubical --safe --guardedness #-}
module TwoPortTicketDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; secEq; fiber; isEquiv; isPropIsEquiv; equiv-proof; _∙ₑ_; invEquiv; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; univalence; pathToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Bool using (Bool; false; true; notEquiv; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop; Σ-cong-equiv-fst; Σ-contractFst)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.HITs.PropositionalTruncation.Base using (squash₁)
open import Cubical.HITs.Pushout.Base using (Pushout; push)
import FiberGrowth
import Cubical.HITs.PropositionalTruncation.Properties as Trunc
import GenerativeHandoffClockClassification as Clock
import GenerativeNativeHandoffClock as Native
import ConversionFrameFlightAdmission as Arithmetic
import GenerativeRequestEcho
import TicketCompilation as Encoded
import TwoPort as Port

private
  Based : Port.TwoPort → Type₁
  Based X = isEquiv (λ (p : Port.standard ≡ X) → subst Port.Address p false)

  -- Elimination of the mere labeling goes only into isEquiv, a proposition.
  -- The chart itself does not supply a canonical choice of an address.
  based : (X : Port.TwoPort) → Based X
  based X = Trunc.rec (isPropIsEquiv _) (λ e → subst Based (Σ≡Prop (λ _ → squash₁) (ua e)) (snd Clock.two-classes)) (snd X)

marked-contractible : isContr (Σ Port.TwoPort Port.Address)
marked-contractible .fst = Port.standard , false
marked-contractible .snd (X , x) i = p i , toPathP {A = λ j → Port.Address (p j)} reaches i
  where
  route = equiv-proof (based X) x .fst
  p = fst route
  reaches = snd route

-- Payload may itself be a higher type. Giving a ticket's distinguished
-- address trivializes exactly its two-port chart, leaving payload intact.
module Tickets {ℓ} (S : Type ℓ) where
  Total = Σ[ X ∈ Port.TwoPort ] (S × Port.Address X)

  payload : Total → S
  payload = λ z → fst (snd z)

  at : S → Bool → Total
  at s b = Port.standard , s , b

  private
    section : S → Total
    section s = at s false
    recovers : (z : Total) → section (payload z) ≡ z
    recovers (X , s , x) i = fst (marked i) , s , snd (marked i)
      where marked = snd marked-contractible (X , x)

  total-space : Total ≃ S
  total-space = isoToEquiv (iso payload section (λ _ → refl) recovers)

  module Local {m} (Y : Type m) (P : S → Bool → Y) where
    -- The identification with the local reading is part of an extension.
    -- In particular, for Y = Type, evidence can have distinct symmetries.
    Agreements : (Total → Y) → Type _
    Agreements Q = (s : S) (b : Bool) → Q (at s b) ≡ P s b
    Extension = Σ (Total → Y) Agreements

    private
      functions : (S → Y) ≃ (Total → Y)
      functions = isoToEquiv (iso (λ v z → v (payload z)) (λ q s → q (section s))
        (λ q → funExt λ z → cong q (recovers z)) (λ _ → refl))

      p₀ p₁ : S → Y
      p₀ s = P s false
      p₁ s = P s true

      Span = Σ[ u ∈ singl p₀ ] (fst u ≡ p₁)
      Pointwise = Σ[ q ∈ (S → Y) ] ((s : S) (b : Bool) → q s ≡ P s b)

      split : Pointwise → Span
      split (q , a) = (q , (λ i s → a s false (~ i))) , (λ i s → a s true i)

      join : Span → Pointwise
      join ((q , left) , right) = q , λ s → λ { false i → left (~ i) s ; true i → right i s }

      cones : Pointwise ≃ Span
      cones = isoToEquiv (iso split join (λ _ → refl) recover)
        where
        recover : (d : Pointwise) → join (split d) ≡ d
        recover (q , a) = cong (q ,_) (funExt λ s → funExt λ { false → refl ; true → refl })

    -- Classifies the whole space of global meanings plus their specified
    -- local identifications, rather than only deciding inhabitation.
    classify : Extension ≃ ((s : S) → P s false ≡ P s true)
    classify = invEquiv (Σ-cong-equiv-fst {B = Agreements} functions)
      ∙ₑ cones ∙ₑ Σ-contractFst {B = λ u → fst u ≡ p₁} (isContrSingl p₀) ∙ₑ invEquiv funExtEquiv

  module Predicate {e} (P : S → Bool → Type e) where
    private module M = Local (Type e) P
    open M using (Extension) public
    survives : Extension ≃ ((s : S) → P s false ≃ P s true)
    survives = M.classify ∙ₑ equivΠCod (λ _ → univalence)

-- A local service indexed by raw ticket words can use every such chart
-- exactly when its even/odd ticket predicates agree for each payload.
module Wire {e} (P : ℕ → Type e) where
  Total = Σ Port.TwoPort Encoded.Ticket
  private
    module T = Tickets ℕ
    module D = T.Predicate (λ n b → P (Encoded.pack n b))
    functions : (T.Total → Type e) ≃ (Total → Type e)
    functions = isoToEquiv (iso
      (λ f v → f (fst v , lower (snd v)))
      (λ g z → g (fst z , lift (snd z))) (λ _ → refl) (λ _ → refl))

  Agrees : (Total → Type e) → Type (ℓ-suc e)
  Agrees Q = (n : ℕ) (b : Bool) → Q (Port.standard , lift (n , b)) ≡ P (Encoded.pack n b)
  Extension = Σ (Total → Type e) Agrees

  survives : Extension ≃ ((n : ℕ) → P (Encoded.pack n false) ≃ P (Encoded.pack n true))
  survives = invEquiv (Σ-cong-equiv-fst {B = Agrees} functions) ∙ₑ D.survives

  -- The certificate moves the predicate along the same arbitrary
  -- externally supplied semantic path as the independent reply itself.
  module Resume (global : Extension) (sent a : ℕ) (p : Clock.Edge) where
    private
      v = Native.decode a
      module Old = GenerativeRequestEcho.Handoff.Captured.Reopen Port.TwoPort Encoded.Ticket
        Port.standard (Native.decode sent) p using (output; output-β)
      local : (v : Encoded.Ticket Port.standard) → fst global (Port.standard , v) ≡ P (Encoded.encode v)
      local (lift (n , b)) = snd global n b

    carried : P a ≃ P (Clock.Experiment.number sent a p)
    carried = pathToEquiv (sym (cong P (Arithmetic.pack-decode a)) ∙ sym (local v)
      ∙ cong (fst global) (λ i → sym p i , subst-filler Encoded.Ticket (sym p) v i)
      ∙ local (subst Encoded.Ticket (sym p) v) ∙ cong (λ z → P (Encoded.encode z)) (sym (Old.output-β v)))

  -- Each payload needs just one observed rotating callback as a test
  -- for the existence of a global interpretation. The incoming ticket
  -- is independent of the arbitrarily fixed outgoing grant.
  turn = true ∷ []
  from-one-turn : (sent : ℕ) →
    ((n : ℕ) → P (Encoded.pack n false) ≃ P (Native.Run.output turn sent (Encoded.pack n false))) → Extension
  from-one-turn sent pass = invEq survives λ n →
    subst (λ a → P (Encoded.pack n false) ≃ P a) (turned n) (pass n)
    where
    turned : (n : ℕ) → Native.Run.output turn sent (Encoded.pack n false) ≡ Encoded.pack n true
    turned n = Native.Run.output-law turn sent (Encoded.pack n false) ∙ Native.move-pack turn n false

-- Grow the payload type itself by gluing an arbitrarily shaped new
-- chart to the old. Both maps may identify cases. Save the actual
-- equivalence comparing the two ports at every old payload.
module Grow {o n b e} {Old : Type o} {New : Type n} {Seam : Type b}
  (l : Seam → Old) (r : Seam → New) (P : Pushout l r → Bool → Type e) where
  module Pred = Tickets.Predicate (Pushout l r) P
  module G = FiberGrowth.Growth l r (λ x → P x false ≃ P x true)

  restrict : Pred.Extension → G.Saved
  restrict interpretation = G.restrict (fst Pred.survives interpretation)

  -- A new payload must license a correspondence of its evidence types.
  -- At a glued case that correspondence must transport to the old
  -- chosen one. All higher paths between possible repairs are retained.
  new-obligations : (saved : G.Saved) → fiber restrict saved ≃ G.Residual saved
  new-obligations saved = Σ-cong-equiv-fst {B = λ all → G.restrict all ≡ saved} Pred.survives
    ∙ₑ G.growth-obligations saved

-- The same local evidence type at both addresses admits two distinct
-- extensions. The identifications on the local observations are data.
module DistinctPassports where
  module D = Tickets.Predicate Unit (λ _ _ → Bool)

  keep flip : D.Extension
  keep = invEq D.survives (λ _ → idEquiv Bool)
  flip = invEq D.survives (λ _ → notEquiv)

  distinct : keep ≡ flip → ⊥
  distinct h = false≢true (cong (λ f → fst (f tt) false)
    (sym (secEq D.survives (λ _ → idEquiv Bool))
    ∙ cong (fst D.survives) h ∙ secEq D.survives (λ _ → notEquiv)))

-- Each side of this attachment licenses a Boolean equivalence at
-- its only case. The two seam identifications act differently on the
-- evidence, so *every* choice at the old cut resists a global extension.
module TwistedArrival where
  module T = FiberGrowth.Twisted
  P : Pushout T.pt T.pt → Bool → Type₀
  P x false = Bool
  P x true = T.Options x
  module Gate = Grow T.pt T.pt P

  old : Gate.G.Saved
  old _ = idEquiv Bool
  fresh : Gate.G.Added
  fresh _ = idEquiv Bool

  cannot-repair : (s : Gate.G.Saved) → Gate.G.Residual s → ⊥
  cannot-repair s (next , meets) = T.no-residual (λ x → fst (s x) false)
    ((λ y → fst (next y) false) , (λ z i → fst (meets z i) false))

  cannot-carry : (s : Gate.G.Saved) → fiber Gate.restrict s → ⊥
  cannot-carry s extension = cannot-repair s (fst (Gate.new-obligations s) extension)
