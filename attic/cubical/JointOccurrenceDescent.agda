{-# OPTIONS --cubical --safe --guardedness #-}
module JointOccurrenceDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEquiv; invEq; secEq; retEq; _∙ₑ_; equivΠCod; equivΠ; idEquiv; isEquiv; equiv-proof)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma using (_×_; ΣPath≃PathΣ; Σ-cong-equiv-snd; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.HITs.PropositionalTruncation as Tr
import Cubical.HITs.S1 as Circle

-- A target's second reading may have a different type after the first
-- reading moves. Both readings are evaluated at the same destination i.
module Readings {o a b} {Occurrence : Type o} {A : Type a} (B : A → Type b)
  (first : Occurrence → A) (second : (i : Occurrence) → B (first i)) where

  publish : Occurrence → Σ A B
  publish i = first i , second i

  JointLift : (view : Σ A B) → Type _
  JointLift (x , y) = Σ[ i ∈ Occurrence ] Σ[ p ∈ (first i ≡ x) ]
    PathP (λ t → B (p t)) (second i) y

  unpack : (view : Σ A B) → fiber publish view ≃ JointLift view
  unpack view = Σ-cong-equiv-snd (λ i → invEquiv ΣPath≃PathΣ)

  -- A continuation can inspect the occurrence, first path and dependent
  -- second path. The change of representation preserves this entire type.
  continue : ∀ {e} (view : Σ A B) (P : JointLift view → Type e) →
    ((l : fiber publish view) → P (fst (unpack view) l)) ≃ ((l : JointLift view) → P l)
  continue view P = equivΠ {B' = P} (unpack view) (λ _ → idEquiv _)

-- L and R include all local receipts and their local proofs at an occurrence.
-- Both native projections are fixed when asking whether a rejoin exists.
module Occurrences {o a b} {Occurrence : Type o} (L : Occurrence → Type a) (R : Occurrence → Type b) where
  Joint = Σ[ i ∈ Occurrence ] L i × R i
  Marginals = (Σ Occurrence L) × (Σ Occurrence R)

  separate : Joint → Marginals
  separate (i , l , r) = (i , l) , (i , r)

  Same : Marginals → Type _
  Same ((i , _) , (j , _)) = i ≡ j

  private
    synchronize : Joint → Σ Marginals Same
    synchronize j = separate j , refl

    join : Σ Marginals Same → Joint
    join (((i , l) , (_ , r)) , p) = i , l , subst R (sym p) r

    recover : (m : Σ Marginals Same) → synchronize (join m) ≡ m
    recover (((i , l) , (j , r)) , p) =
      J (λ j p → (r : R j) →
          synchronize (join (((i , l) , (j , r)) , p)) ≡ (((i , l) , (j , r)) , p))
        (λ r → cong (λ s → synchronize (i , l , s)) (substRefl {B = R} r)) p r

  pullback : Joint ≃ Σ Marginals Same
  pullback = isoToEquiv (iso synchronize join recover
    (λ { (i , l , r) → cong (λ t → i , l , t) (substRefl {B = R} r) }))

  -- For two already supplied marginal receipts, the space of all
  -- possible coherent completions is the identity type of their origins.
  guard : (m : Marginals) → fiber separate m ≃ Same m
  guard m = Σ-cong-equiv-fst {B = λ z → fst z ≡ m} pullback
    ∙ₑ invEquiv (fiberProjEquiv Marginals Same m)

  -- Supporting every authored readout after dropping the guard is stronger
  -- than finding one completion. Testing the path-valued readout suffices
  -- to recover contractibility, including the higher uniqueness of the guard.
  descend-any : ∀ {e} (m : Marginals) → isContr (Same m) →
    (P : Type e) (s : fiber separate m → P) → fiber (λ (x : P) _ → x) s
  descend-any m (c , center) P s =
    s (invEq (guard m) c) , funExt λ w →
      cong s (cong (invEq (guard m)) (center (fst (guard m) w)) ∙ retEq (guard m) w)

  all-readouts-force-unique : (m : Marginals) →
    ((P : Type o) (s : fiber separate m → P) → fiber (λ (x : P) _ → x) s) → isContr (Same m)
  all-readouts-force-unique m all = c , λ p → funExt⁻ law (invEq (guard m) p) ∙ secEq (guard m) p
    where
    have = all (Same m) (fst (guard m))
    c = fst have
    law = snd have

  -- The target publication may omit many incompatible pairs. Coverage is
  -- needed only on keys the consumer can request. No representative is chosen.
  module Consumer {k e} {Key : Type k} (view : Key → Marginals)
    (funded : (k : Key) → Tr.∥ Same (view k) ∥₁) (P : Key → Type e) where

    Section = (k : Key) → P k
    Local = (k : Key) → fiber separate (view k) → P k
    OnPath = (k : Key) → Same (view k) → P k

    restrict : Section → Local
    restrict f k _ = f k

    on-path : Local ≃ OnPath
    on-path = isoToEquiv (iso
      (λ f k p → f k (invEq (guard (view k)) p))
      (λ h k t → h k (fst (guard (view k)) t))
      (λ h → funExt λ k → funExt λ p → cong (h k) (secEq (guard (view k)) p))
      (λ f → funExt λ k → funExt λ t → cong (f k) (retEq (guard (view k)) t)))

    private
      global : (k : Key) → P k ≃ (Tr.∥ Same (view k) ∥₁ → P k)
      global k = isoToEquiv (iso (λ v _ → v) (λ f → f (funded k))
        (λ f → funExt λ x → cong f (Tr.squash₁ (funded k) x)) (λ _ → refl))

      distribute : ∀ {d} {Q : (k : Key) → (Same (view k) → P k) → Type d} →
        ((k : Key) → Σ (Same (view k) → P k) (Q k)) ≃ (Σ OnPath (λ h → (k : Key) → Q k (h k)))
      distribute = isoToEquiv (iso (λ f → (λ k → fst (f k)) , λ k → snd (f k))
        (λ h k → fst h k , snd h k) (λ _ → refl) (λ _ → refl))

    -- These equivalences hold for the *particular* authored dependent
    -- readout, at every supplied key, including its path to a global section.
    set-readout : (sets : (k : Key) → isSet (P k)) (s : Local) →
      fiber restrict s ≃ ((k : Key) → 2-Constant (fst on-path s k))
    set-readout sets s =
      Σ-cong-equiv-snd (λ f → congEquiv on-path)
      ∙ₑ Σ-cong-equiv-fst {B = λ z → fst z ≡ fst on-path s}
           (equivΠCod (λ k → global k ∙ₑ Tr.trunc→Set≃ (sets k)) ∙ₑ distribute)
      ∙ₑ invEquiv (fiberProjEquiv OnPath (λ h → (k : Key) → 2-Constant (h k)) (fst on-path s))

    groupoid-readout : (groups : (k : Key) → isGroupoid (P k)) (s : Local) →
      fiber restrict s ≃ ((k : Key) → 3-Constant (fst on-path s k))
    groupoid-readout groups s =
      Σ-cong-equiv-snd (λ f → congEquiv on-path)
      ∙ₑ Σ-cong-equiv-fst {B = λ z → fst z ≡ fst on-path s}
           (equivΠCod (λ k → global k ∙ₑ Tr.trunc→Gpd≃ (groups k)) ∙ₑ distribute)
      ∙ₑ invEquiv (fiberProjEquiv OnPath (λ h → (k : Key) → 3-Constant (h k)) (fst on-path s))


-- In the independent-coordinate case this is exactly the forgetful map
-- from a fiber of the vector publication to the two ordinary lift receipts.
module TwoReaders {o a b} {O : Type o} {A : Type a} {B : Type b}
  (r : O → A) (s : O → B) (x : A) (y : B) where
  module V = Readings (λ _ → B) r s
  module M = Occurrences (λ i → r i ≡ x) (λ i → s i ≡ y)

  marginals : fiber V.publish (x , y) → M.Marginals
  marginals h = M.separate (fst (V.unpack (x , y)) h)

  exact : (m : M.Marginals) → fiber marginals m ≃ M.Same m
  exact m = Σ-cong-equiv-fst {B = λ h → M.separate h ≡ m} (V.unpack (x , y)) ∙ₑ M.guard m

-- The two publications may change by independent receipt maps. They must
-- name one map of underlying occurrences. Projecting transport down to
-- the two marginals then identifies exactly the residual higher question.
module Change {o o′ a a′ b b′} {O : Type o} {O′ : Type o′} (f : O → O′)
  {L : O → Type a} {L′ : O′ → Type a′} (left : (i : O) → L i → L′ (f i))
  {R : O → Type b} {R′ : O′ → Type b′} (right : (i : O) → R i → R′ (f i)) where
  module Old = Occurrences L R
  module New = Occurrences L′ R′

  joints : Old.Joint → New.Joint
  joints (i , l , r) = f i , left i l , right i r

  endpoints : Old.Marginals → New.Marginals
  endpoints ((i , l) , (j , r)) = (f i , left i l) , f j , right j r

  carry : {m : Old.Marginals} → fiber Old.separate m → fiber New.separate (endpoints m)
  carry (w , p) = joints w , cong endpoints p

  path-of-carry : (m : Old.Marginals) (w : fiber Old.separate m) →
    fst (New.guard (endpoints m)) (carry w) ≡ cong f (fst (Old.guard m) w)
  path-of-carry m (w , p) = J (λ m p →
      fst (New.guard (endpoints m)) (carry (w , p)) ≡ cong f (fst (Old.guard m) (w , p)))
    (substRefl {B = New.Same} {x = New.separate (joints w)} refl ∙ sym (cong (cong f) (substRefl {B = Old.Same} {x = Old.separate w} refl))) p

  -- A particular target guard may be impossible to recover from old
  -- receipts even though both endpoint receipt maps were available.
  preimages : (m : Old.Marginals) (v : fiber New.separate (endpoints m)) →
    fiber (carry {m}) v ≃ fiber (λ (p : Old.Same m) → cong f p)
                               (fst (New.guard (endpoints m)) v)
  preimages m v = Σ-cong-equiv-snd (λ u → congEquiv (New.guard (endpoints m))
                                          ∙ₑ compPathlEquiv (sym (path-of-carry m u)))
    ∙ₑ Σ-cong-equiv-fst {B = λ p → cong f p ≡ fst (New.guard (endpoints m)) v} (Old.guard m)
  -- All new guards at a fixed pair have unique old preimages exactly
  -- when the change induces an equivalence on paths between these origins.
  preserves : (m : Old.Marginals) → isEquiv (λ (p : Old.Same m) → cong f p) → isEquiv (carry {m})
  preserves m paths .equiv-proof v = isOfHLevelRespectEquiv 0 (invEquiv (preimages m v))
    (paths .equiv-proof (fst (New.guard (endpoints m)) v))

  reflects : (m : Old.Marginals) → isEquiv (carry {m}) → isEquiv (λ (p : Old.Same m) → cong f p)
  reflects m changes .equiv-proof p =
    subst (λ q → isContr (fiber (λ (u : Old.Same m) → cong f u) q)) (secEq e p)
      (isOfHLevelRespectEquiv 0 (preimages m (invEq e p)) (changes .equiv-proof (invEq e p)))
    where e = New.guard (endpoints m)

  embedding-suffices : isEmbedding f → (m : Old.Marginals) → isEquiv (carry {m})
  embedding-suffices embed m = preserves m (embed (fst (fst m)) (fst (snd m)))

  embedding-required : ((i : O) → L i) → ((i : O) → R i) →
    ((m : Old.Marginals) → isEquiv (carry {m})) → isEmbedding f
  embedding-required l r changes i j = reflects ((i , l i) , (j , r j)) (changes _)

-- Two fixed, trivial local receipts on the same clock endpoint. Independently
-- verifying both receipts leaves an integer choice of how their runs meet.
module Clock where
  module O = Occurrences {Occurrence = Circle.S¹} (λ _ → Unit) (λ _ → Unit)
  shown : O.Marginals
  shown = (Circle.base , tt) , (Circle.base , tt)

  completions : fiber O.separate shown ≃ ℤ
  completions = O.guard shown ∙ₑ isoToEquiv Circle.ΩS¹Isoℤ

  module K = O.Consumer (λ (_ : Unit) → shown) (λ _ → Tr.∣ refl ∣₁) (λ _ → ℤ)

  signed : K.Local
  signed _ = fst completions

  no-endpoint-reader : fiber K.restrict signed → ⊥
  no-endpoint-reader (global , agrees) = 0≢1-ℤ (sym (at (pos 0)) ∙ at (pos 1))
    where
    at : (z : ℤ) → global tt ≡ z
    at z = funExt⁻ (funExt⁻ agrees tt) (invEq completions z) ∙ secEq completions z

  -- Change a contractible occurrence space into the clock while keeping
  -- both physical readouts trivial. Each new marginal has a mere old
  -- preimage. Even the selected new pair is literally the image of the
  -- selected old pair. Its one-turn relative completion has no old lift.
  module FromPoint = Change {O = Unit} {O′ = Circle.S¹} (λ _ → Circle.base)
    {L = λ _ → Unit} {L′ = λ _ → Unit} (λ _ t → t)
    {R = λ _ → Unit} {R′ = λ _ → Unit} (λ _ t → t)

  marginal : Unit × Unit → Circle.S¹ × Unit
  marginal (i , ticket) = Circle.base , ticket

  no-marginal-births : (m : Circle.S¹ × Unit) → Tr.∥ fiber marginal m ∥₁
  no-marginal-births (z , ticket) = Tr.map (λ p → (tt , ticket) , λ i → p i , ticket)
    (Circle.isConnectedS¹ z)

  selected : FromPoint.Old.Marginals
  selected = (tt , tt) , (tt , tt)

  same-displays : FromPoint.endpoints selected ≡ shown
  same-displays = refl

  one-turn : fiber O.separate shown
  one-turn = invEq (O.guard shown) Circle.loop

  born-guard : fiber (FromPoint.carry {selected}) one-turn → ⊥
  born-guard witness = 0≢1-ℤ (cong Circle.winding (snd lifted ∙ secEq (O.guard shown) Circle.loop))
    where
    lifted = fst (FromPoint.preimages selected one-turn) witness
