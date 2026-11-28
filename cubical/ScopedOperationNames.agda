{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationNames where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; znots)
open import Cubical.Data.List using (List; []; _∷_; discreteList)
open import Cubical.Data.Maybe using (Maybe; just; nothing; map-Maybe; discreteMaybe; just-inj)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty as Empty using (⊥)
import ScopedOperation as Op
import ScopedOperationSource as Src

-- Operation.words() sends the issuer vat, branch, serial and the complete
-- argument/result ABI suffix. Binding.words() adds the provider's vat,
-- branch and generation. Operation.method is a derived integer index.
Coordinates = ℕ × (ℕ × ℕ)
Descriptor = Coordinates × List ℕ
Pin = Coordinates
Table = List Descriptor

coordinates? : Discrete Coordinates
coordinates? = discreteΣ discreteℕ (λ _ → discreteΣ discreteℕ (λ _ → discreteℕ))

descriptor? : Discrete Descriptor
descriptor? = discreteΣ coordinates? (λ _ → discreteList discreteℕ)

Slot : Table → Type
Slot [] = ⊥
Slot (_ ∷ ds) = Slot ds ⊎ Unit

label : (ds : Table) → Slot ds → Descriptor
label [] ()
label (d ∷ ds) (inl i) = label ds i
label (d ∷ ds) (inr tt) = d

-- Serial uniqueness is per issuing vat and branch. Changing the ABI
-- cannot manufacture a second live declaration with the same coordinates.
Fresh : Descriptor → Table → Type
Fresh d ds = (i : Slot ds) → fst (label ds i) ≡ fst d → ⊥

Unique : Table → Type
Unique [] = Unit
Unique (d ∷ ds) = Fresh d ds × Unique ds

lookup : (ds : Table) → Descriptor → Maybe (Slot ds)
lookup [] h = nothing
lookup (d ∷ ds) h with descriptor? h d
... | yes _ = just (inr tt)
... | no _ = map-Maybe inl (lookup ds h)

lookup-existing : (ds : Table) → Unique ds → (i : Slot ds) → lookup ds (label ds i) ≡ just i
lookup-existing [] u ()
lookup-existing (d ∷ ds) u (inr tt) with descriptor? d d
... | yes _ = refl
... | no n = Empty.rec (n refl)
lookup-existing (d ∷ ds) u (inl i) with descriptor? (label ds i) d
... | yes p = Empty.rec (fst u i (cong fst p))
... | no _ = cong (map-Maybe inl) (lookup-existing ds (snd u) i)

-- A successful lookup identifies exactly the full descriptor supplied.
private
  Names : ∀ ds → Descriptor → Maybe (Slot ds) → Type
  Names ds h nothing = Unit
  Names ds h (just i) = label ds i ≡ h

lookup-name : ∀ ds h → Names ds h (lookup ds h)
lookup-name [] h = tt
lookup-name (d ∷ ds) h with descriptor? h d
... | yes p = sym p
... | no _ = shifted (lookup ds h) (lookup-name ds h)
  where
  shifted : (i : Maybe (Slot ds)) → Names ds h i → Names (d ∷ ds) h (map-Maybe inl i)
  shifted nothing _ = tt
  shifted (just i) p = p

lookup-shift : (ds : Table) (d h : Descriptor) → (fst h ≡ fst d → ⊥) →
  lookup (d ∷ ds) h ≡ map-Maybe inl (lookup ds h)
lookup-shift ds d h apart with descriptor? h d
... | yes p = Empty.rec (apart (cong fst p))
... | no _ = refl

labels-injective : (ds : Table) → Unique ds → (i j : Slot ds) → label ds i ≡ label ds j → i ≡ j
labels-injective ds u i j p = just-inj i j
  (sym (lookup-existing ds u i) ∙ cong (lookup ds) p ∙ lookup-existing ds u j)

module Naming {ℓ} (W : Type ℓ) (base : Src.Renaming.Row W)
              (operation : Descriptor → Op.Operation W) where
  module R = Src.Renaming W
  open R.Row
  row : Table → R.Row
  row [] = base
  row (d ∷ ds) = R.ext (row ds) (operation d)

  Arg : Descriptor → W → Type ℓ
  Arg d = Op.Operation.Arg (operation d)

  Call : Table → W → Type ℓ
  Call ds w = Σ (Slot ds) λ i → Arg (label ds i) w

  command : ∀ ds {w} → Call ds w → Cmd (row ds) w
  command [] (() , _)
  command (d ∷ ds) (inl i , a) = inl (command ds (i , a))
  command (d ∷ ds) (inr tt , a) = inr a

  weaken : ∀ {ds w} (d : Descriptor) → Call ds w → Call (d ∷ ds) w
  weaken d (i , a) = inl i , a

  sends : ∀ ds d {w} (c : Call ds w) →
    command (d ∷ ds) (weaken d c) ≡ R.send (R.insert (row ds) (operation d)) (command ds c)
  sends ds d (i , a) = refl

  view : ∀ ds {w} (c : Call ds w) →
    Op.View (operation (label ds (fst c))) w (snd c) ≃ Ans (row ds) w (command ds c)
  view [] (() , _)
  view (d ∷ ds) (inl i , a) = view ds (i , a)
  view (d ∷ ds) (inr tt , a) = idEquiv _

  destination : ∀ ds {w} (c : Call ds w) (v : Op.View (operation (label ds (fst c))) w (snd c)) →
    dest (row ds) w (command ds c) (fst (view ds c) v)
    ≡ Op.Operation.next (operation (label ds (fst c))) w (snd c) (fst (snd v))
  destination [] (() , _) v
  destination (d ∷ ds) (inl i , a) v = destination ds (i , a) v
  destination (d ∷ ds) (inr tt , a) v = refl

  Public : W → Type ℓ
  Public w = Σ Descriptor (λ d → Arg d w)

  describe : ∀ ds {w} → Call ds w → Public w
  describe ds (i , a) = label ds i , a

  Arrives : ∀ {w} → Public w → W → Type ℓ
  Arrives {w} (d , a) z = Σ[ v ∈ Op.View (operation d) w a ]
    Op.Operation.next (operation d) w a (fst (snd v)) ≡ z

  answers-at : ∀ ds {w} (c : Call ds w) z → Arrives (describe ds c) z ≃
    (Σ[ v ∈ Ans (row ds) w (command ds c) ] dest (row ds) w (command ds c) v ≡ z)
  answers-at [] (() , _) z
  answers-at (d ∷ ds) (inl i , a) z = answers-at ds (i , a) z
  answers-at (d ∷ ds) (inr tt , a) z = idEquiv _

  -- At this receiver and cut, held returns the current, permitted provider
  -- generation only while its declaration and binding are live. The codec
  -- belongs to the descriptor/cut and may reject a malformed payload.
  module Receiver {k} (Raw : Type k) (held : Descriptor → Maybe Pin)
    (write : ∀ d w → Arg d w → Raw) (read : ∀ d w → Raw → Maybe (Arg d w))
    (roundtrip : ∀ d w a → read d w (write d w a) ≡ just a) where

    Packet = Descriptor × (Pin × Raw)

    encode : ∀ ds {w} → Pin → Call ds w → Packet
    encode ds {w} pin (i , a) = let d = label ds i in d , pin , write d w a

    apply : ∀ ds w → Raw → Maybe (Slot ds) → Maybe (Call ds w)
    apply ds w raw nothing = nothing
    apply ds w raw (just i) = map-Maybe (i ,_) (read (label ds i) w raw)

    decode : ∀ ds w → Packet → Maybe (Call ds w)
    decode ds w (h , pin , raw) with discreteMaybe coordinates? (held h) (just pin)
    ... | yes _ = apply ds w raw (lookup ds h)
    ... | no _ = nothing

    round : ∀ ds {w} → Unique ds → (pin : Pin) (c : Call ds w) → held (label ds (fst c)) ≡ just pin →
      decode ds w (encode ds pin c) ≡ just c
    round ds {w} u pin (i , a) live with discreteMaybe coordinates? (held (label ds i)) (just pin)
    ... | no denied = Empty.rec (denied live)
    ... | yes _ = cong (apply ds w (write (label ds i) w a)) (lookup-existing ds u i)
                ∙ cong (map-Maybe (i ,_)) (roundtrip (label ds i) w a)

    retired : ∀ ds w h pin raw → (held h ≡ just pin → ⊥) → decode ds w (h , pin , raw) ≡ nothing
    retired ds w h pin raw gone with discreteMaybe coordinates? (held h) (just pin)
    ... | yes live = Empty.rec (gone live)
    ... | no _ = refl

    encode-injective : ∀ ds w → Unique ds → (pin : Pin) (c d : Call ds w) →
      held (label ds (fst c)) ≡ just pin → held (label ds (fst d)) ≡ just pin →
      encode ds pin c ≡ encode ds pin d → c ≡ d
    encode-injective ds w u pin c d l r p = just-inj c d
      (sym (round ds u pin c l) ∙ cong (decode ds w) p ∙ round ds u pin d r)

    private
      apply-shift : ∀ ds d w raw (i : Maybe (Slot ds)) →
        apply (d ∷ ds) w raw (map-Maybe inl i) ≡ map-Maybe (weaken d) (apply ds w raw i)
      apply-shift ds d w raw nothing = refl
      apply-shift ds d w raw (just i) with read (label ds i) w raw
      ... | just a = refl
      ... | nothing = refl

    decode-shift : ∀ ds d w h pin raw → (fst h ≡ fst d → ⊥) →
      decode (d ∷ ds) w (h , pin , raw) ≡ map-Maybe (weaken d) (decode ds w (h , pin , raw))
    decode-shift ds d w h pin raw apart with discreteMaybe coordinates? (held h) (just pin)
    ... | no _ = refl
    ... | yes _ = cong (apply (d ∷ ds) w raw) (lookup-shift ds d h apart)
                ∙ apply-shift ds d w raw (lookup ds h)

    -- Every accepted packet supplies its exact name, its current pin,
    -- and an argument accepted in that slot at this world. These facts
    -- also apply to packets received from outside the encoder.
    Admitted : ∀ ds w → Packet → Maybe (Call ds w) → Type ℓ
    Admitted ds w packet nothing = Lift Unit
    Admitted ds w (h , pin , raw) (just (i , a)) =
      (held h ≡ just pin) × ((label ds i ≡ h) × (read (label ds i) w raw ≡ just a))

    sound : ∀ ds w p → Admitted ds w p (decode ds w p)
    sound ds w (h , pin , raw) with discreteMaybe coordinates? (held h) (just pin)
    ... | no _ = lift tt
    ... | yes live = check (lookup ds h) (lookup-name ds h)
      where
      check : (s : Maybe (Slot ds)) → Names ds h s → Admitted ds w (h , pin , raw) (apply ds w raw s)
      check nothing _ = lift tt
      check (just i) named = payload (read (label ds i) w raw) refl
        where
        payload : (v : Maybe (Arg (label ds i) w)) → read (label ds i) w raw ≡ v →
          Admitted ds w (h , pin , raw) (map-Maybe (i ,_) v)
        payload nothing _ = lift tt
        payload (just a) read-it = live , named , read-it

    resolved-input : ∀ ds w h pin raw (c : Call ds w) (a : Arg h w) →
      decode ds w (h , pin , raw) ≡ just c → read h w raw ≡ just a → describe ds c ≡ (h , a)
    resolved-input ds w h pin raw (i , v) a found parsed = just-inj _ _
      (sym (cong (map-Maybe (d ,_)) receipt) ∙ cong atName named ∙ cong (map-Maybe (h ,_)) parsed)
      where
      d = label ds i
      atName : Descriptor → Maybe (Public w)
      atName h = map-Maybe (h ,_) (read h w raw)

      checked = subst (Admitted ds w (h , pin , raw)) found (sound ds w (h , pin , raw))
      named = fst (snd checked)
      receipt = snd (snd checked)

    -- Successful resolution preserves the public dependent reply, its law,
    -- and the exact requested continuation cut for that decoded argument.
    resolved-at : ∀ ds w h pin raw (c : Call ds w) (a : Arg h w) →
      decode ds w (h , pin , raw) ≡ just c → read h w raw ≡ just a → (z : W) →
      Arrives (h , a) z ≃
        (Σ[ v ∈ Ans (row ds) w (command ds c) ] dest (row ds) w (command ds c) v ≡ z)
    resolved-at ds w h pin raw c a found parsed z =
      pathToEquiv (cong (λ k → Arrives k z) (sym (resolved-input ds w h pin raw c a found parsed)))
      ∙ₑ answers-at ds c z

  -- Adding a public declaration may change other entries in the receiver's
  -- live registry. An old request needs agreement only at its own pin.
  module Import {k} (Raw : Type k) (before after : Descriptor → Maybe Pin)
    (write : ∀ d w → Arg d w → Raw) (read : ∀ d w → Raw → Maybe (Arg d w))
    (rt : ∀ d w a → read d w (write d w a) ≡ just a) where
    module Old = Receiver Raw before write read rt
    module New = Receiver Raw after write read rt

    local : ∀ ds w h pin raw → before h ≡ after h →
      New.decode ds w (h , pin , raw) ≡ Old.decode ds w (h , pin , raw)
    local ds w h pin raw eq with discreteMaybe coordinates? (after h) (just pin)
                               | discreteMaybe coordinates? (before h) (just pin)
    ... | yes _ | yes _ = refl
    ... | no _  | no _  = refl
    ... | yes q | no n  = Empty.rec (n (eq ∙ q))
    ... | no n  | yes q = Empty.rec (n (sym eq ∙ q))

    retain : ∀ ds d w h pin raw → (fst h ≡ fst d → ⊥) → before h ≡ after h →
      New.decode (d ∷ ds) w (h , pin , raw) ≡ map-Maybe (weaken d) (Old.decode ds w (h , pin , raw))
    retain ds d w h pin raw apart eq =
      New.decode-shift ds d w h pin raw apart ∙ cong (map-Maybe (weaken d)) (local ds w h pin raw eq)

-- Two Bool → Bool declarations at the same issuing vat and branch have
-- different serials. Both accept the runtime Boolean word 1.
module Reissued (base : Src.Renaming.Row Unit) where
  older newer : Descriptor
  older = (7 , 4 , 0) , 1 ∷ 1 ∷ []
  newer = (7 , 4 , 1) , 1 ∷ 1 ∷ []
  table = newer ∷ older ∷ []
  pin : Pin
  pin = 3 , 2 , 5

  unique : Unique table
  unique = fresh , (λ ()) , tt
    where
    fresh : Fresh newer (older ∷ [])
    fresh (inl ())
    fresh (inr tt) p = znots (cong (λ a → snd (snd a)) p)

  abi : Op.Operation Unit
  Op.Operation.Arg abi _ = Bool
  Op.Operation.Reply abi _ _ = Bool
  Op.Operation.next abi w _ _ = w
  Op.Operation.Law abi _ _ _ _ _ = Unit

  module N = Naming Unit base (λ _ → abi)

  write-bit : Bool → ℕ
  write-bit false = 0
  write-bit true = 1

  read-bit : ℕ → Maybe Bool
  read-bit zero = just false
  read-bit (suc zero) = just true
  read-bit (suc (suc _)) = nothing

  bit-round : (b : Bool) → read-bit (write-bit b) ≡ just b
  bit-round false = refl
  bit-round true = refl

  module Vat = N.Receiver ℕ (λ _ → just pin) (λ _ _ → write-bit)
                 (λ _ _ → read-bit) (λ _ _ → bit-round)

  older-call newer-call : N.Call table tt
  older-call = inl (inr tt) , true
  newer-call = inr tt , true

  older-agrees : Vat.decode table tt (older , pin , 1) ≡ just older-call
  older-agrees = Vat.round table unique pin older-call refl

  newer-agrees : Vat.decode table tt (newer , pin , 1) ≡ just newer-call
  newer-agrees = Vat.round table unique pin newer-call refl

  wrong-abi : Vat.decode table tt ((fst older , 0 ∷ 1 ∷ []) , pin , 1) ≡ nothing
  wrong-abi = refl

  bad-argument : Vat.decode table tt (older , pin , 2) ≡ nothing
  bad-argument = refl

  stale-generation : Vat.decode table tt (older , (3 , 2 , 4) , 1) ≡ nothing
  stale-generation = refl
