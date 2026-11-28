{-# OPTIONS --cubical --safe --guardedness #-}
module QueryAlternativeBridge where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; propBiimpl→Equiv; equiv-proof; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Foundations.Path using (3-ConstantCompChar; PathP≡compPath; compPathr-cancel; compPathrEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Transport using (substComposite; transport⁻Transport)
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rUnit; lCancel; cong-∙)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2; isPropΠ3; isSetΠ; isSetΣSndProp)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import Cubical.Data.FinData.Base as F
import QueryAlternativeGrowth as Growth
open import Cubical.Data.Unit.Base using (Unit*)

-- Inspect the occurrence before specializing its length. This eliminator
-- also computes when a menu has been transported along a path.
private
  Cases : ∀ {ℓ n} → (F.Fin n → Type ℓ) → Type ℓ
  Cases {n = zero}  P = Unit*
  Cases {n = suc n} P = P F.zero × ((i : F.Fin n) → P (F.suc i))

  use-cases : ∀ {ℓ n} (P : F.Fin n → Type ℓ) → Cases P → (i : F.Fin n) → P i
  use-cases P c F.zero    = fst c
  use-cases P c (F.suc i) = snd c i

  cases : ∀ {ℓ n} (P : F.Fin (suc n) → Type ℓ) →
    P F.zero → ((i : F.Fin n) → P (F.suc i)) → (i : F.Fin (suc n)) → P i
  cases P first later = use-cases P (first , later)

-- A chart fixes the actual path between every pair of resident results.
-- Composition is the triangle law of groupoid descent.
module Charts {z} {Z : Type z} (groupoid : isGroupoid Z) where
  module On {i} {Index : Type i} (v : Index → Z) where
    Triangle : 2-Constant v → Type _
    Triangle e = ∀ i j k → e i j ∙ e j k ≡ e i k
    Chart = Σ (2-Constant v) Triangle
    triangles-prop : ∀ e → isProp (Triangle e)
    triangles-prop e = isPropΠ3 λ i j k → groupoid _ _ _ _
    charts-set : isSet Chart
    charts-set = isSetΣSndProp (isSetΠ λ i → isSetΠ λ j → groupoid _ _) triangles-prop
    same-chart : {c d : Chart} → (∀ i j → fst c i j ≡ fst d i j) → c ≡ d
    same-chart eq = Σ≡Prop triangles-prop (funExt λ i → funExt (eq i))
    descent : Chart → 3-Constant v
    descent (e , triangles) = 3-ConstantCompChar v e triangles

    -- This is the very 3-constant structure consumed by the existing
    -- experiment-chart descent theorem. All authored comparisons survive.
    chart-descent : Chart ≃ 3-Constant v
    chart-descent = isoToEquiv (iso descent explicit restore (λ x → same-chart λ i j → refl))
      where
      explicit : 3-Constant v → Chart
      explicit h = 3-Constant.link h , λ i j k →
        transport (PathP≡compPath _ _ _) (3-Constant.coh₁ h i j k)
      restore : ∀ h → descent (explicit h) ≡ h
      3-Constant.link (restore h t) = 3-Constant.link h
      3-Constant.coh₁ (restore h t) i j k =
        transport⁻Transport (PathP≡compPath _ _ _) (3-Constant.coh₁ h i j k) t

    -- The comparison via a common receiving result b.
    star : {b : Z} → ((i : Index) → v i ≡ b) → Chart
    star leg = (λ i j → leg i ∙ sym (leg j)) , λ i j k →
      sym (assoc (leg i) (sym (leg j)) (leg j ∙ sym (leg k))) ∙
      cong (leg i ∙_) (assoc (sym (leg j)) (leg j) (sym (leg k)) ∙
        cong (_∙ sym (leg k)) (lCancel (leg j)) ∙ sym (lUnit (sym (leg k))))

    module To (old : Chart) (b : Z) where
      Legs = (i : Index) → v i ≡ b
      Fits : Legs → Type _
      Fits p = ∀ i j → fst old i j ∙ p j ≡ p i
      fits-prop : ∀ p → isProp (Fits p)
      fits-prop p = isPropΠ2 λ i j → groupoid _ _ _ _
      Row = Σ Legs Fits

      -- Test other donors against one anchor once the old chart is settled.
      module At (a : Index) where
        Checks : Legs → Type _
        Checks p = ∀ i → fst old i a ∙ p a ≡ p i

        derive : (q : v a ≡ b) → Row
        derive q = (λ i → fst old i a ∙ q) , λ i j →
          assoc (fst old i j) (fst old j a) q ∙ cong (_∙ q) (snd old i j a)

        bridge : Row ≃ (v a ≡ b)
        bridge = isoToEquiv (iso (λ row → fst row a) derive
          (λ q → cong (_∙ q) (sym (3-Constant.link≡refl (descent old) a)) ∙ sym (lUnit q))
          (λ row → Σ≡Prop fits-prop (funExt λ i → snd row i a)))

        validate : ∀ p → Fits p ≃ Checks p
        validate p = propBiimpl→Equiv (fits-prop p) (isPropΠ λ i → groupoid _ _ _ _)
          (λ fits i → fits i a)
          (λ checks → subst Fits (funExt checks) (snd (derive (p a))))

        -- Change of delegate from a to j, then to i, gives the bridge
        -- predicted at i by asking a directly.
        reroute : ∀ i j q → fst old i j ∙ fst (derive q) j ≡ fst (derive q) i
        reroute i j q = snd (derive q) i j

  module Receiving {a} (A : Type a) (read : A → Z) where
    module M = Growth.Menus A
    open M using (Menu; Slot; Grow)
    module At (m : Menu) (fresh : A) where
      grown : Menu
      grown = suc (fst m) , cases (λ _ → A) fresh (snd m)
      inclusion : Grow m grown
      inclusion i = F.suc i , refl
      module Old = On (λ i → read (snd m i))
      module New = On (λ i → read (snd grown i))

      restrict : New.Chart → Old.Chart
      restrict (e , c) = (λ i j → e (F.suc i) (F.suc j)) , λ i j k →
        c (F.suc i) (F.suc j) (F.suc k)

      module Existing (old : Old.Chart) where
        module To = Old.To old (read fresh)
        -- The homotopy fiber fixes the previously settled comparisons.
        Upgrade = fiber restrict old

        extract : Upgrade → To.Row
        extract ((e , triangles) , fixed) = (λ i → e (F.suc i) F.zero) , λ i j →
          cong (_∙ e (F.suc j) F.zero) (sym (cong (λ c → fst c i j) fixed)) ∙
          triangles (F.suc i) (F.suc j) F.zero

        via : To.Row → (i : Slot grown) → read (snd grown i) ≡ read fresh
        via row = cases _ refl (fst row)

        install : To.Row → Upgrade
        install row = New.star (via row) , Old.same-chart λ i j →
          sym (cong (_∙ sym (fst row j)) (snd row i j)) ∙
          compPathr-cancel (sym (fst row j)) (fst old i j)

        rows : Upgrade ≃ To.Row
        rows = isoToEquiv (iso extract install
          (λ row → Σ≡Prop To.fits-prop (funExt λ i → sym (rUnit (fst row i))))
          (λ { ((e , tri) , fixed) → Σ≡Prop (λ x → Old.charts-set _ _) (New.same-chart
            (recover e tri fixed)) }))
          where
          recover : (e : 2-Constant (λ i → read (snd grown i))) (tri : New.Triangle e)
            (fixed : restrict (e , tri) ≡ old) → ∀ i j →
            fst (fst (install (extract ((e , tri) , fixed)))) i j ≡ e i j
          recover e tri fixed = cases (λ i → (j : Slot grown) → Wanted i j)
            (cases (Wanted F.zero) diagonal outward)
            (λ i → cases (Wanted (F.suc i)) (sym (rUnit _)) (settled i))
            where
            Wanted : Slot grown → Slot grown → Type _
            Wanted i j = fst (fst (install (extract ((e , tri) , fixed)))) i j ≡ e i j
            diagonal : Wanted F.zero F.zero
            diagonal = sym (lUnit refl) ∙ 3-Constant.link≡refl (New.descent (e , tri)) F.zero
            outward : ∀ j → Wanted F.zero (F.suc j)
            outward = λ j → sym (lUnit _) ∙
              sym (3-Constant.link≡symlink (New.descent (e , tri)) F.zero (F.suc j))
            settled : ∀ i j → Wanted (F.suc i) (F.suc j)
            settled = λ i j → sym (cong (_∙ sym (e (F.suc j) F.zero))
              (tri (F.suc i) (F.suc j) F.zero)) ∙
              compPathr-cancel (sym (e (F.suc j) F.zero)) (e (F.suc i) (F.suc j))

        -- This classifies complete extended charts, including the reverse
        -- and new diagonal comparisons and all triangles, at the given cut.
        upgrades : (anchor : Slot m) → Upgrade ≃ (read (snd m anchor) ≡ read fresh)
        upgrades anchor = rows ∙ₑ To.At.bridge anchor

        settled : (a : Slot m) (donor : read (snd m a) ≡ read fresh) →
          isContr (fiber (fst (upgrades a)) donor)
        settled a = equiv-proof (snd (upgrades a))

    -- A general receiving map may alias two slots or change their
    -- representatives along a nontrivial path.
    module Reindex {m n : Menu} (f : Grow m n) where
      module Source = On (λ i → read (snd m i))
      module Target = On (λ j → read (snd n j))
      address : Slot m → Slot n
      address i = fst (f i)
      along : ∀ i → read (snd m i) ≡ read (snd n (address i))
      along i = cong read (snd (f i))

      pull : {b : Z} → ((j : Slot n) → read (snd n j) ≡ b) →
        (i : Slot m) → read (snd m i) ≡ b
      pull legs i = along i ∙ legs (address i)

      module Check (small : Source.Chart) (large : Target.Chart) (b : Z) where
        module S = Source.To small b
        module T = Target.To large b
        Commutes = (i j : Slot m) → fst small i j ∙ along j ≡
          along i ∙ fst large (address i) (address j)

        -- One settled target row suffices to detect every failed comparison
        -- square of this map: its last leg can be cancelled. In particular
        -- a slot contraction must account for the old path between aliases.
        commutes-iff : (row : T.Row) → Commutes ≃ S.Fits (pull (fst row))
        commutes-iff (legs , fits) = propBiimpl→Equiv
          (isPropΠ2 λ i j → groupoid _ _ _ _) (S.fits-prop _) forward reflect
          where
          finish : ∀ i j →
            (along i ∙ fst large (address i) (address j)) ∙ legs (address j) ≡ pull legs i
          finish i j = sym (assoc _ _ _) ∙ cong (along i ∙_) (fits (address i) (address j))

          forward : Commutes → S.Fits (pull legs)
          forward squares i j = assoc _ _ _ ∙
            cong (_∙ legs (address j)) (squares i j) ∙ finish i j

          reflect : S.Fits (pull legs) → Commutes
          reflect checked i j = invEq (congEquiv (compPathrEquiv (legs (address j))))
            (sym (assoc _ _ _) ∙ checked i j ∙ sym (finish i j))

    compose : {m n k : Menu} → Grow m n → Grow n k → Grow m k
    compose f g i = fst (g (fst (f i))) , snd (f i) ∙ snd (g (fst (f i)))

    pull-composes : {m n k : Menu} (f : Grow m n) (g : Grow n k)
      {b : Z} (legs : (j : Slot k) → read (snd k j) ≡ b) →
      Reindex.pull (compose f g) legs ≡ Reindex.pull f (Reindex.pull g legs)
    pull-composes f g legs = funExt λ i →
      cong (_∙ legs (fst (g (fst (f i))))) (cong-∙ read (snd (f i)) (snd (g (fst (f i))))) ∙
      sym (assoc _ _ _)

    module Successive (m : Menu) (b c : A) (anchor : Slot m) where
      module First = At m b
      module Next = At First.grown c
      module Fixed (old : First.Old.Chart) where
        module Before = First.Existing old
        Direct = fiber (λ after → First.restrict (Next.restrict after)) old
        Staged = Σ Before.Upgrade (λ mid → Next.Existing.Upgrade (fst mid))

        split : Direct → Staged
        split (after , p) = (Next.restrict after , p) , after , refl

        join : Staged → Direct
        join ((mid , p) , after , q) = after , cong First.restrict q ∙ p

        stages : Direct ≃ Staged
        stages = isoToEquiv (iso split join
          (λ { ((mid , p) , after , q) → J
            (λ mid q → (p : First.restrict mid ≡ old) →
              split (join ((mid , p) , after , q)) ≡ ((mid , p) , after , q))
            (λ p i → (Next.restrict after , lUnit p (~ i)) , after , refl) q p })
          (λ { (after , p) → Σ≡Prop (λ _ → First.Old.charts-set _ _) refl }))

        -- Ask the old anchor about b, and b about c. This is the complete
        -- space of direct upgrades to the two-new-alternative menu.
        two-bridges : Direct ≃ ((read (snd m anchor) ≡ read b) × (read b ≡ read c))
        two-bridges = stages ∙ₑ
          Σ-cong-equiv-snd (λ mid → Next.Existing.upgrades (fst mid) F.zero) ∙ₑ
          Σ-cong-equiv-fst {B = λ _ → read b ≡ read c} (Before.upgrades anchor)

        -- The path to c visible from the old anchor has the same action on
        -- dependent continuations as the two submitted donor paths in order.
        composite : (u : Direct) →
          fst (fst u) (F.suc (F.suc anchor)) (F.suc F.zero) ∙
          fst (fst u) (F.suc F.zero) F.zero ≡ fst (fst u) (F.suc (F.suc anchor)) F.zero
        composite u = snd (fst u) _ _ _

        resume : ∀ {ℓ} (K : Z → Type ℓ) (u : Direct) (k : K (read (snd m anchor))) →
          subst K (fst (fst u) (F.suc (F.suc anchor)) F.zero) k ≡
          subst K (fst (fst u) (F.suc F.zero) F.zero)
            (subst K (fst (fst u) (F.suc (F.suc anchor)) (F.suc F.zero)) k)
        resume K u k = cong (λ p → subst K p k) (sym (composite u)) ∙
          substComposite K _ _ k

module Native where
  open import Cubical.HITs.S1 as Clock using (S¹; base; isGroupoidS¹; ΩS¹; winding)
  open import Cubical.Data.Int using (ℤ; pos; isSetℤ; 0≢1-ℤ)
  open import Cubical.Data.Empty.Base using (⊥)
  import NativeReplyWinding as History
  import InteractionMachine as Machine
  module ClockCharts = Charts isGroupoidS¹
  module R = ClockCharts.Receiving History.Fixed (λ h → fst (fst h))

  receipt : ℤ → History.Fixed
  receipt z = History.run z , History.packet-constant z

  -- Both legs are read from the admitted typed events in this source
  -- play. They end at the same clock, yielding a relative loop at base.
  relative : History.Fixed → ΩS¹
  relative ((t , history) , same) =
    let n , first , last = History.E.inputs t history
    in snd (snd last) ∙ sym (snd (snd first))

  next-command : ℤ → History.E.M.Op base
  next-command z = Machine.offer
    (History.Dispatch.Cut.resume base (History.Dispatch.capture base (snd (History.run z))))

  module Donors (x y : ℤ) where
    which : F.Fin 2 → ℤ
    which = cases _ x (λ _ → y)
    menu : R.M.Menu
    menu = 1 , λ i → receipt (which i)
    module Added = R.At menu (receipt (pos 0))
    -- The two old occurrences already agree by the identity clock path.
    old : Added.Old.Chart
    old = (λ _ _ → refl) , (λ _ _ _ → sym (lUnit refl))
    module Check = Added.Existing old

    -- Each donor submits the relative clock path of its own actual run
    -- for transport to the new occurrence.
    quoted : Check.To.Legs
    quoted i = relative (snd menu i)

    compatible : Check.To.Fits quoted ≃ (x ≡ y)
    compatible = propBiimpl→Equiv (Check.To.fits-prop quoted) (isSetℤ _ _) measure construct
      where
      measure : Check.To.Fits quoted → x ≡ y
      measure fits = sym (History.reads x) ∙ cong winding
        (sym (fits F.zero F.one) ∙ sym (lUnit (quoted F.one))) ∙ History.reads y
      construct : x ≡ y → Check.To.Fits quoted
      construct equal i j = sym (lUnit (quoted j)) ∙
        cong (λ z → relative (receipt z)) (same j ∙ sym (same i))
        where
        same : (k : F.Fin 2) → which k ≡ x
        same = cases (λ k → which k ≡ x) refl (λ _ → sym equal)

    -- A chosen bridge can carry any integer winding. The upgraded chart
    -- must retain that choice even though every run emitted (47,88,88).
    choices : Check.Upgrade ≃ ℤ
    choices = Check.upgrades F.zero ∙ₑ isoToEquiv Clock.ΩS¹Isoℤ

    -- These very windings determine which request the live image issues
    -- after opening each captured history.
    same-command : Check.To.Fits quoted → next-command x ≡ next-command y
    same-command fits = cong next-command (fst compatible fits)

    from-command : next-command x ≡ next-command y → Check.To.Fits quoted
    from-command p = invEq compatible
      (sym (History.displayed x) ∙ cong History.decode-display p ∙ History.displayed y)

  -- All proposed transports exist individually. The joined screenshot
  -- would resume at two distinguishable next commands.
  conflicting : Donors.Check.To.Fits (pos 0) (pos 1) (Donors.quoted (pos 0) (pos 1)) → ⊥
  conflicting p = 0≢1-ℤ (fst (Donors.compatible (pos 0) (pos 1)) p)
