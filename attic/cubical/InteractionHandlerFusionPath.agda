{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandlerFusionPath where

open import Cubical.Foundations.Prelude hiding (_▷_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; lCancel; rCancel)
open import Cubical.Foundations.Transport using (substComposite)
import ResidentProtocol as RP
import InteractionMachine as I
import InteractionHandler as A
import InteractionHandlerFusion as F
open A.Adapter using (Memory)
open RP.Signature using (World)

record Cut (ℓ : Level) : Type (ℓ-suc ℓ) where
  constructor at
  field
    protocol : RP.Signature ℓ ℓ ℓ
    world : World protocol
open Cut

Live : ∀ {ℓ} → Cut ℓ → Type ℓ
Live X = I.Live (protocol X) (world X)

-- The index is what running the stages separately does to an actual
-- resident. Inserting an identity or changing brackets preserves the
-- index by function computation, even for different private memories.
infixr 15 _▷_
data Layout {ℓ} : {X Y : Cut ℓ} → (Live X → Live Y) → Type (ℓ-suc ℓ) where
  idle : ∀ {X} → Layout {X = X} {Y = X} (λ m → m)
  single : ∀ {X Y} (a : A.Adapter (protocol X) (protocol Y)) (w : Memory a (world X) (world Y)) →
    Layout {X = X} {Y = Y} (λ m → A.Run.mount a m w)
  _▷_ : ∀ {X Y Z} {g : Live X → Live Y} {h : Live Y → Live Z} →
    Layout {X = X} {Y = Y} g → Layout {X = Y} {Y = Z} h → Layout {X = X} {Y = Z} (λ m → h (g m))

compile : ∀ {ℓ} {X Y : Cut ℓ} {g} → Layout {X = X} {Y = Y} g → A.Adapter (protocol X) (protocol Y)
compile {X = X} idle = A.Immediate.ordinary (protocol X) (protocol X)
compile (single a w) = a
compile (l ▷ r) = F.Compose.fused (compile l) (compile r)

initial : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) → Memory (compile l) (world X) (world Y)
initial {X = X} idle = I.direct (world X)
initial (single a w) = w
initial (_▷_ {Y = Y} l r) = world Y , initial l , initial r

-- The source and destination worlds and every middle cut may have moved
-- since compilation. Interpret the residual memories that are present now.
layered : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) {s t} →
  I.Live (protocol X) s → Memory (compile l) s t → I.Live (protocol Y) t
layered idle m w = I.attach w m
layered (single a _) m w = A.Run.mount a m w
layered (l ▷ r) m (cut , v , w) = layered r (layered l m v) w

mounts : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) {s t}
  (m : I.Live (protocol X) s) (w : Memory (compile l) s t) →
  A.Run.mount (compile l) m w ≡ layered l m w
mounts {X = X} idle m w = A.Immediate.ordinary-law (protocol X) (protocol X) m w
mounts (single a _) m w = refl
mounts (l ▷ r) m (cut , v , w) =
  F.Compose.mounts (compile l) (compile r) m v w
  ∙ mounts r (A.Run.mount (compile l) m v) w
  ∙ congS (λ n → layered r n w) (mounts l m v)

private
  starts : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) (m : Live X) →
    layered l m (initial l) ≡ g m
  starts idle m = I.attach-direct m
  starts (single a _) m = refl
  starts (l ▷ r) m = congS (λ n → layered r n (initial r)) (starts l m) ∙ starts r _

compiled : ∀ {ℓ} {X Y : Cut ℓ} {g} → Layout {X = X} {Y = Y} g → Live X → Live Y
compiled l m = A.Run.mount (compile l) m (initial l)

sound : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) (m : Live X) → compiled l m ≡ g m
sound l m = mounts l m (initial l) ∙ starts l m

-- Canonical comparisons use the specified layered execution. Thus any
-- sequence of these comparisons, including identity insertions, has a
-- chosen coherence. Other paths between the same residents may differ.
compare : ∀ {ℓ} {X Y : Cut ℓ} {g} (l r : Layout {X = X} {Y = Y} g) (m : Live X) → compiled l m ≡ compiled r m
compare l r m = sound l m ∙ sym (sound r m)

left-unit : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) (m : Live X) →
  compiled (idle ▷ l) m ≡ compiled l m
left-unit l = compare (idle ▷ l) l

right-unit : ∀ {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) (m : Live X) →
  compiled (l ▷ idle) m ≡ compiled l m
right-unit l = compare (l ▷ idle) l

module Routes {ℓ} {X Y : Cut ℓ} {g : Live X → Live Y} (m : Live X) where
  Plan = Layout {X = X} {Y = Y} g
  private module C = I.Cuts {S = protocol Y}

  triangle : (a b c : Plan) → compare a b m ∙ compare b c m ≡ compare a c m
  triangle a b c = sym (assoc p (sym q) (q ∙ sym r)) ∙ cong (p ∙_)
    (assoc (sym q) q (sym r) ∙ cong (_∙ sym r) (lCancel q) ∙ sym (lUnit (sym r)))
    where p = sound a m
          q = sound b m
          r = sound c m

  data Via : Plan → Plan → Type (ℓ-suc ℓ) where
    stop : ∀ {a} → Via a a
    visit : ∀ {a z} (b : Plan) → Via b z → Via a z

  itinerary : ∀ {a z} → Via a z → compiled a m ≡ compiled z m
  itinerary stop = refl
  itinerary {a} (visit b tail) = compare a b m ∙ itinerary tail

  normal : ∀ {a z} (u : Via a z) → itinerary u ≡ compare a z m
  normal {a} stop = sym (rCancel (sound a m))
  normal {a} {z} (visit b tail) = cong (compare a b m ∙_) (normal tail) ∙ triangle a b z

  -- Transport the actual event history at each rebracketing. The final
  -- history, including the dependent replies, equals direct transport.
  carry : ∀ {a z} → Via a z → C.Prefix (compiled a m) → C.Prefix (compiled z m)
  carry stop h = h
  carry {a} (visit b tail) h = carry tail (subst C.Prefix (compare a b m) h)

  direct : ∀ {a z} (u : Via a z) (h : C.Prefix (compiled a m)) →
    carry u h ≡ subst C.Prefix (compare a z m) h
  direct {a} stop h = sym (substRefl {B = C.Prefix} h)
    ∙ cong (λ p → subst C.Prefix p h) (sym (rCancel (sound a m)))
  direct {a} {z} (visit b tail) h = direct tail (subst C.Prefix (compare a b m) h)
    ∙ sym (substComposite C.Prefix (compare a b m) (compare b z m) h)
    ∙ cong (λ p → subst C.Prefix p h) (triangle a b z)

  same-cut : ∀ {a z} (u v : Via a z) (h : C.Prefix (compiled a m)) →
    Path (Σ (World (protocol Y)) (I.Live (protocol Y)))
      (C.cut (carry u h) , C.resume (carry u h)) (C.cut (carry v h) , C.resume (carry v h))
  same-cut u v h = congS (λ p → C.cut p , C.resume p) (direct u h ∙ sym (direct v h))

-- These are the two successive rebracketing routes of the pentagon for
-- four actual, independently initialized layers, each itself a layout.
module Four {ℓ} {U V W X Y : Cut ℓ}
  {a : Live U → Live V} {b : Live V → Live W} {c : Live W → Live X} {d : Live X → Live Y}
  (l : Layout {X = U} {Y = V} a) (r : Layout {X = V} {Y = W} b)
  (s : Layout {X = W} {Y = X} c) (t : Layout {X = X} {Y = Y} d) (m : Live U) where
  private module R = Routes {X = U} {Y = Y} {g = λ v → d (c (b (a v)))} m
  begin = ((l ▷ r) ▷ s) ▷ t
  end = l ▷ (r ▷ (s ▷ t))

  short long : R.Via begin end
  short = R.visit ((l ▷ r) ▷ (s ▷ t)) (R.visit end R.stop)
  long = R.visit ((l ▷ (r ▷ s)) ▷ t) (R.visit (l ▷ ((r ▷ s) ▷ t)) (R.visit end R.stop))

  pentagon : R.itinerary long ≡ R.itinerary short
  pentagon = R.normal long ∙ sym (R.normal short)

  prefix-pentagon : (h : I.Cuts.Prefix (compiled begin m)) → R.carry long h ≡ R.carry short h
  prefix-pentagon h = R.direct long h ∙ sym (R.direct short h)

module Repair {ℓ} {X Y : Cut ℓ} {g} (l : Layout {X = X} {Y = Y} g) where
  private
    module R = A.Run (compile l)
    module P = RP.Protocol (protocol Y)
    module C = I.Cuts {S = protocol Y}

  continue : (z : World (protocol Y)) → R.Entries z → I.Live (protocol Y) z
  continue _ (_ , m , w) = layered l m w

  residual : ∀ {z} (b : P.Program R.Entries z) → R.Exec.U.run b ≡ I.Install.prefix (protocol Y) b continue
  residual b = R.Exec.readback b ∙ R.Exec.installs R.Exec.close b ∙
    cong (I.Install.prefix (protocol Y) b) (funExt λ z → funExt λ { (_ , m , w) → mounts l m w })

  -- The callback is captured in the middle of its actual remaining
  -- finite repair. Its eventual return supplies the newly reached middle
  -- worlds and memories, on which the separately mounted layers resume.
  reopen : ∀ {z} (b : P.Program R.Entries z) (h : C.Prefix (R.Exec.U.run b)) →
    Σ[ rem ∈ P.Program R.Entries (C.cut h) ] I.Install.prefix (protocol Y) rem continue ≡ C.resume h
  reopen b h = fst saved , sym (residual (fst saved)) ∙ snd saved
    where saved = R.Exec.capture b h
