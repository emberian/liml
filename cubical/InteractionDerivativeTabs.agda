{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeTabs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (isSet-subst)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; Discrete→isSet)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _≟_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Nat.Base using (ℕ; _+_)
open import Cubical.Data.Unit.Base using (Unit; tt)
import InteractionDerivative as D

-- Breadstuffs, docs/deos/DEOS-VIEW-RICHNESS-EXPANSION.md, “tabs”:
-- selectedSlot is model state and selectTurn changes it. The layout walks
-- every panel for declaration-order cursor allocation. Here the live
-- content subscription follows the selected key while the store retains
-- all panels. Panel models, views, and update packets may differ by key.
module Tabs {k a d b e} (K : Type k) (decide : Discrete K)
    (Model : K → D.Edits a d) (Panel : K → D.Edits b e)
    (panel : (j : K) → D.View (Model j) (Panel j)) where

  Store = (j : K) → D.State (Model j)
  Workspace = Σ[ selected ∈ K ] Store
  Screen = Σ[ selected ∈ K ] D.State (Panel selected)

  data Command (w : Workspace) : Type (ℓ-max k d) where
    edit : (j : K) → D.Delta (Model j) (snd w j) → Command w
    focus : K → Command w

  data Message (s : Screen) : Type (ℓ-max k (ℓ-max b e)) where
    idle : Message s
    increment : D.Delta (Panel (fst s)) (snd s) → Message s
    switch : (j : K) → D.State (Panel j) → Message s

  private
    module Write (m : Store) (j : K) (u : D.Delta (Model j) (m j)) where
      at : ∀ t → Dec (j ≡ t) → D.State (Model t)
      at t (no _) = m t
      at t (yes p) = D.apply (Model t) (m t) (subst (λ i → D.Delta (Model i) (m i)) p u)

  put : (m : Store) (j : K) → D.Delta (Model j) (m j) → Store
  put m j u t = Write.at m j u t (decide j t)

  put-here : (m : Store) (j : K) (u : D.Delta (Model j) (m j)) → put m j u j ≡ D.apply (Model j) (m j) u
  put-here m j u with decide j j
  ... | no absent = rec (absent refl)
  ... | yes p = cong (D.apply (Model j) (m j))
    (isSet-subst {B = λ i → D.Delta (Model i) (m i)} (Discrete→isSet decide) p u)

  put-elsewhere : (m : Store) (j : K) (u : D.Delta (Model j) (m j)) (t : K) →
    (j ≡ t → ⊥) → put m j u t ≡ m t
  put-elsewhere m j u t neq with decide j t
  ... | no _ = refl
  ... | yes p = rec (neq p)

  work : D.Edits (ℓ-max k a) (ℓ-max k d)
  work .D.State = Workspace
  work .D.Delta = Command
  work .D.apply (s , m) (edit j u) = s , put m j u
  work .D.apply (_ , m) (focus j) = j , m

  display : D.Edits (ℓ-max k b) (ℓ-max k (ℓ-max b e))
  display .D.State = Screen
  display .D.Delta = Message
  display .D.apply s idle = s
  display .D.apply (j , x) (increment u) = j , D.apply (Panel j) x u
  display .D.apply s (switch j y) = j , y

  show : Workspace → Screen
  show (s , m) = s , D.render (panel s) (m s)

  private
    module Delivery (s : K) (m : Store) (j : K) (u : D.Delta (Model j) (m j)) where
      notice : Dec (j ≡ s) → Message (show (s , m))
      notice (no _) = idle
      notice (yes p) = increment (D.derive (panel s) (m s) (subst (λ i → D.Delta (Model i) (m i)) p u))

      sound : (choice : Dec (j ≡ s)) → D.apply display (show (s , m)) (notice choice) ≡
        (s , D.render (panel s) (Write.at m j u s choice))
      sound (no _) = refl
      sound (yes p) i = s , D.exact (panel s) (m s) (subst (λ j → D.Delta (Model j) (m j)) p u) i

  tabs : D.View work display
  tabs .D.render = show
  tabs .D.derive (s , m) (edit j u) = Delivery.notice s m j u (decide j s)
  tabs .D.derive (s , m) (focus j) = switch j (D.render (panel j) (m j))
  tabs .D.exact (s , m) (edit j u) = Delivery.sound s m j u (decide j s)
  tabs .D.exact (s , m) (focus j) = refl

  hidden : (s : K) (m : Store) (j : K) (u : D.Delta (Model j) (m j)) → (j ≡ s → ⊥) →
    D.derive tabs (s , m) (edit j u) ≡ idle
  hidden s m j u neq with decide j s
  ... | no _ = refl
  ... | yes p = rec (neq p)

  subscribed : (j : K) (m : Store) (u : D.Delta (Model j) (m j)) →
    D.derive tabs (j , m) (edit j u) ≡ increment (D.derive (panel j) (m j) u)
  subscribed j m u with decide j j
  ... | no n = rec (n refl)
  ... | yes p = cong (λ v → increment (D.derive (panel j) (m j) v))
    (isSet-subst {B = λ i → D.Delta (Model i) (m i)} (Discrete→isSet decide) p u)

  -- An earlier idle notification must not discard the underlying write.
  -- The very next selection emits a snapshot in the selected panel's type.
  reveal : (s : K) (m : Store) (j : K) (u : D.Delta (Model j) (m j)) →
    D.derive tabs (D.apply work (s , m) (edit j u)) (focus j) ≡
    switch j (D.render (panel j) (D.apply (Model j) (m j) u))
  reveal s m j u = cong (λ x → switch j (D.render (panel j) x)) (put-here m j u)

  -- A second edit may depend on the previous state of its own cell.
  -- Reuse its original typed payload along the untouched-cell equality.
  module Independent (m : Store) (j k′ : K) (apart : j ≡ k′ → ⊥)
      (u : D.Delta (Model j) (m j)) (v : D.Delta (Model k′) (m k′)) where
    private
      after-j = put m j u
      after-k = put m k′ v
      keep-k = put-elsewhere m j u k′ apart
      keep-j = put-elsewhere m k′ v j (λ q → apart (sym q))
      u′ = subst (D.Delta (Model j)) (sym keep-j) u
      v′ = subst (D.Delta (Model k′)) (sym keep-k) v

    first-j = put after-j k′ v′
    first-k = put after-k j u′

    private
      same-j : first-j j ≡ first-k j
      same-j = put-elsewhere after-j k′ v′ j (λ q → apart (sym q)) ∙ put-here m j u
        ∙ (λ i → D.apply (Model j) (keep-j (~ i)) (subst-filler (D.Delta (Model j)) (sym keep-j) u i))
        ∙ sym (put-here after-k j u′)

      same-k : first-j k′ ≡ first-k k′
      same-k = put-here after-j k′ v′
        ∙ sym (λ i → D.apply (Model k′) (keep-k (~ i)) (subst-filler (D.Delta (Model k′)) (sym keep-k) v i))
        ∙ sym (put-here m k′ v) ∙ sym (put-elsewhere after-k j u′ k′ apart)

      at-key : (t : K) → Dec (j ≡ t) → Dec (k′ ≡ t) → first-j t ≡ first-k t
      at-key t (yes p) _ = subst (λ i → first-j i ≡ first-k i) p same-j
      at-key t (no _) (yes p) = subst (λ i → first-j i ≡ first-k i) p same-k
      at-key t (no j≠t) (no k≠t) = put-elsewhere after-j k′ v′ t k≠t ∙ put-elsewhere m j u t j≠t
        ∙ sym (put-elsewhere m k′ v t k≠t) ∙ sym (put-elsewhere after-k j u′ t j≠t)

    commute : first-j ≡ first-k
    commute = funExt λ t → at-key t (decide j t) (decide k′ t)

  Profile = (j : K) → D.State (Panel j)
  profile : Store → Profile
  profile m j = D.render (panel j) (m j)

  private
    same-panel : (j : K) {x y : D.State (Panel j)} → Path Screen (j , x) (j , y) → x ≡ y
    same-panel j {x} {y} p = subst (λ q → PathP (λ i → D.State (Panel (q i))) x y)
      (Discrete→isSet decide j j (cong fst p) refl) (λ i → snd (p i))

  -- The stores have the same responses to every possible next focus if
  -- and only if their entire dependent profiles of panel displays agree.
  focus-profile : (s : K) (m n : Store) →
    ((j : K) → show (D.apply work (s , m) (focus j)) ≡ show (D.apply work (s , n) (focus j))) →
    profile m ≡ profile n
  focus-profile s m n probes = funExt λ j → same-panel j (probes j)

  profile-focus : (s : K) (m n : Store) → profile m ≡ profile n →
    (j : K) → show (D.apply work (s , m) (focus j)) ≡ show (D.apply work (s , n) (focus j))
  profile-focus s m n eq j i = j , eq i j

  -- Any saved representation that can open every tab must decode this
  -- profile. Identical summaries force all future focus observations to agree.
  summary-bound : ∀ {c} {S : Type c} (save : Store → S) (open-tab : S → Profile) →
    ((m : Store) (j : K) → open-tab (save m) j ≡ profile m j) →
    (m n : Store) → save m ≡ save n → profile m ≡ profile n
  summary-bound save open-tab adequate m n p =
    sym (funExt (adequate m)) ∙ cong open-tab p ∙ funExt (adequate n)

  -- A cache of the selected screen alone fails as soon as one offscreen
  -- key has two different displayable states at the same visible screen.
  missing-tab : (s j : K) (m n : Store) → profile m s ≡ profile n s →
    (profile m j ≡ profile n j → ⊥) →
    (resume : Screen → K → Screen) →
    ((w : Workspace) (k : K) → resume (show w) k ≡ show (D.apply work w (focus k))) → ⊥
  missing-tab s j m n same different resume correct = different (same-panel j
    (sym (correct (s , m) j) ∙ cong (λ v → resume v j) (λ i → s , same i) ∙ correct (s , n) j))

-- Changing the hidden flag is a Boolean toggle. The currently open
-- tab is a natural-number counter with additive edits.
module Example where
  cells : Bool → D.Edits ℓ-zero ℓ-zero
  cells false .D.State = ℕ
  cells false .D.Delta _ = ℕ
  cells false .D.apply n d = n + d
  cells true .D.State = Bool
  cells true .D.Delta _ = Unit
  cells true .D.apply b _ = not b

  module T = Tabs Bool _≟_ cells cells (λ j → D.identity (cells j))

  store : Bool → T.Store
  store flag false = 7
  store flag true = flag

  offscreen : D.derive T.tabs (false , store false) (T.edit true tt) ≡ T.idle
  offscreen = T.hidden false (store false) true tt (λ p → false≢true (sym p))

  opened : D.derive T.tabs (D.apply T.work (false , store false) (T.edit true tt)) (T.focus true) ≡ T.switch true true
  opened = T.reveal false (store false) true tt

  cannot-reopen-from-counter : (resume : T.Screen → Bool → T.Screen) →
    ((w : T.Workspace) (j : Bool) → resume (T.show w) j ≡ T.show (D.apply T.work w (T.focus j))) → ⊥
  cannot-reopen-from-counter = T.missing-tab false true (store false) (store true) refl false≢true
