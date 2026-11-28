{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFeedbackAsync where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ResidentProtocol as RP
open RP using (Signature)
open Signature
import InteractionFeedback as Feedback
import InteractionMachine as I
open I using (Live; offer; react)

-- Each resident publishes a held value at its current world. The emission
-- after a delivery has the type belonging to the actual successor world.
record Port {ℓ} (S : Signature ℓ ℓ ℓ) : Type (ℓ-suc ℓ) where
  field
    Signal : World S → Type ℓ
    Trigger : (x : World S) → Command S x → Type ℓ
    emit : ∀ {x} → Signal x → (o : Command S x) → (a : Answer S x o) →
           Signal (next S x o a)
open Port

record Cell {ℓ} {S : Signature ℓ ℓ ℓ} (P : Port S) : Type ℓ where
  constructor cell
  field
    at : World S
    held : Signal P at
    live : Live S at
open Cell

private variable ℓ : Level

delivery : {S : Signature ℓ ℓ ℓ} {P : Port S} (l : Cell P) →
  Answer S (at l) (offer (live l)) → Cell P
delivery {S = S} {P} (cell x h m) a =
  cell (next S x (offer m) a) (emit P h (offer m) a) (react m a)

-- Trigger types depend on the addressed command alone. Routing can read
-- the other side's current signal; the other side never reacts on this turn.
Sample : {S T : Signature ℓ ℓ ℓ} → Port S → Port T → Type ℓ
Sample {S = S} {T} P Q = ∀ {x} → (o : Command S x) → Trigger P x o →
  (y : World T) → Signal Q y → Answer S x o

module Network {S T : Signature ℓ ℓ ℓ} (P : Port S) (Q : Port T)
               (to-left : Sample P Q) (to-right : Sample Q P) where

  State = Cell P × Cell Q
  Channels = (Σ (World S) (Signal P)) × (Σ (World T) (Signal Q))

  channels : State → Channels
  channels (l , r) = (at l , held l) , (at r , held r)

  Interface : Signature ℓ ℓ ℓ
  World Interface = Channels
  Command Interface ((x , _) , (y , _)) = Command S x × Command T y
  Answer Interface ((x , _) , (y , _)) (o , p) = Trigger P x o ⊎ Trigger Q y p
  next Interface ((x , h) , (y , k)) (o , p) (inl u) =
    (next S x o a , emit P h o a) , (y , k)
    where a = to-left o u y k
  next Interface ((x , h) , (y , k)) (o , p) (inr v) =
    (x , h) , (next T y p b , emit Q k p b)
    where b = to-right p v x h

  left-event : (l : Cell P) → Type ℓ
  left-event l = Trigger P (at l) (offer (live l))
  right-event : (r : Cell Q) → Type ℓ
  right-event r = Trigger Q (at r) (offer (live r))

  readL : (l : Cell P) (r : Cell Q) → left-event l → Answer S (at l) (offer (live l))
  readL l r u = to-left (offer (live l)) u (at r) (held r)
  readR : (l : Cell P) (r : Cell Q) → right-event r → Answer T (at r) (offer (live r))
  readR l r v = to-right (offer (live r)) v (at l) (held l)

  stepL : (l : Cell P) (r : Cell Q) → left-event l → Cell P
  stepL l r u = delivery l (readL l r u)
  stepR : (l : Cell P) (r : Cell Q) → right-event r → Cell Q
  stepR l r v = delivery r (readR l r v)

  -- At a pair of known channel states exactly two private continuations
  -- remain. The outer interface already carries both committed signals.
  Residual : Channels → Type ℓ
  Residual ((x , _) , (y , _)) = Live S x × Live T y

  announce : ∀ {z} → Residual z → Command Interface z
  announce {((x , h) , (y , k))} (m , n) = offer m , offer n

  deliver : ∀ {z} (q : Residual z) (a : Answer Interface z (announce {z} q)) →
    Residual (next Interface z (announce {z} q) a)
  deliver {((x , h) , (y , k))} (m , n) (inl u) =
    react m (to-left (offer m) u y k) , n
  deliver {((x , h) , (y , k))} (m , n) (inr v) =
    m , react n (to-right (offer n) v x h)

  module Semantics = Feedback.Unfold Interface Residual
    (λ {z} → announce {z}) (λ {z} → deliver {z})

  run : (l : Cell P) (r : Cell Q) → Live Interface (channels (l , r))
  run l r = Semantics.run {s = channels (l , r)} (live l , live r)

  -- Any interpreter satisfying the same asynchronous feedback equations,
  -- even by paths of offers and answer types, has the same entire behavior.
  unique : (f : Semantics.Interpreter) → Semantics.Equations f → (l : Cell P) (r : Cell Q) →
    f {s = channels (l , r)} (live l , live r) ≡ run l r
  unique f eq l r = Semantics.unique f eq {s = channels (l , r)} (live l , live r)

  -- One receipt retains both entire residents, including the untouched
  -- mailbox and continuation. Both delivery orders can reuse the second
  -- external trigger because they have advanced only the opposite resident.
  module Square (l : Cell P) (r : Cell Q) (u : left-event l) (v : right-event r) where
    l₁ = stepL l r u
    r₁ = stepR l r v

    LR RL : State
    LR = l₁ , stepR l₁ r v
    RL = stepL l r₁ u , r₁

    committed : Type ℓ
    committed = (l₁ ≡ stepL l r₁ u) × (stepR l₁ r v ≡ r₁)

    separate : LR ≡ RL → committed
    separate h = cong fst h , cong snd h

    assemble : committed → LR ≡ RL
    assemble (p , q) i = p i , q i

    square-components : (LR ≡ RL) ≃ committed
    square-components = isoToEquiv (iso separate assemble (λ _ → refl) (λ _ → refl))

    -- This suffices even if the two deliveries have different successor
    -- worlds. Congruence transports both the emitted signal and the live
    -- residual. Different answers can still give equal whole cells.
    stable-reads : readL l r u ≡ readL l r₁ u → readR l₁ r v ≡ readR l r v → LR ≡ RL
    stable-reads p q = assemble (cong (delivery l) p , cong (delivery r) q)

    capture : State → Σ (World Interface) (Live Interface)
    capture (m , n) = channels (m , n) , run m n

    scheduled-left : (channels LR , react (react (run l r) (inl u)) (inr v)) ≡ capture LR
    scheduled-left = refl
    scheduled-right : (channels RL , react (react (run l r) (inr v)) (inl u)) ≡ capture RL
    scheduled-right = refl

    commute : committed →
      Path (Σ (World Interface) (Live Interface))
        (channels LR , react (react (run l r) (inl u)) (inr v))
        (channels RL , react (react (run l r) (inr v)) (inl u))
    commute eq = cong capture (assemble eq)

    module History = I.Cuts {S = Interface}

    -- A later reply can have different types on the two orders. Transport
    -- the entire dependent prefix and identify its reopened continuation.
    carry-future : (eq : committed) →
      (h : History.Prefix (run (fst LR) (snd LR))) →
      Σ[ k ∈ History.Prefix (run (fst RL) (snd RL)) ]
        Path (Σ (World Interface) (Live Interface))
          (History.cut h , History.resume h) (History.cut k , History.resume k)
    carry-future eq = J
      (λ (other : State) _ → (h : History.Prefix (run (fst LR) (snd LR))) →
         Σ[ k ∈ History.Prefix (run (fst other) (snd other)) ]
           Path (Σ (World Interface) (Live Interface))
             (History.cut h , History.resume h) (History.cut k , History.resume k))
      (λ h → h , refl) (assemble eq)

module Copy where
  open import Cubical.Data.Bool using (Bool; true; false; false≢true)
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.List.Base using (List; []; _∷_)
  open import Cubical.Data.Empty.Base using (⊥)

  register : Signature ℓ-zero ℓ-zero ℓ-zero
  World register = Bool
  Command register _ = Bool
  Answer register _ _ = Bool
  next register _ _ a = a

  publications : Port register
  Signal publications x = Σ[ b ∈ Bool ] b ≡ x
  Trigger publications _ _ = Unit
  emit publications _ _ a = a , refl

  copy : Sample publications publications
  copy _ _ _ (b , _) = b

  module C = Network publications publications (λ {x} → copy {x}) (λ {x} → copy {x})

  display : (b : Bool) → Live register b
  offer (display b) = b
  react (display b) a = display a

  endpoint : Bool → Cell publications
  endpoint b = cell b (b , refl) (display b)

  module Clash = C.Square (endpoint true) (endpoint false) tt tt

  -- The first delivery copies the as-yet idle peer. The second reads
  -- the first receiver's newly committed value. Both visible offers have
  -- settled to the first sampled value; further deliveries cannot change it.
  schedule : List Bool → C.State → C.State
  schedule [] z = z
  schedule (false ∷ ds) (l , r) = schedule ds (C.stepL l r tt , r)
  schedule (true ∷ ds)  (l , r) = schedule ds (l , C.stepR l r tt)

  quiet : (ds : List Bool) (b : Bool) →
    schedule ds (endpoint b , endpoint b) ≡ (endpoint b , endpoint b)
  quiet [] b = refl
  quiet (false ∷ ds) b = quiet ds b
  quiet (true ∷ ds) b = quiet ds b

  view : C.State → Bool × Bool
  view (l , r) = offer (C.run l r)

  after-LR : (ds : List Bool) → view (schedule ds Clash.LR) ≡ (false , false)
  after-LR ds = cong view (quiet ds false)

  after-RL : (ds : List Bool) → view (schedule ds Clash.RL) ≡ (true , true)
  after-RL ds = cong view (quiet ds true)

  distinct-after : (ds es : List Bool) →
    view (schedule ds Clash.LR) ≡ view (schedule es Clash.RL) → ⊥
  distinct-after ds es h = false≢true (cong fst (sym (after-LR ds) ∙ h ∙ after-RL es))
