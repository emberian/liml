{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestArchive where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.HLevels using (HLevel; isOfHLevel; isOfHLevelRetract)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ReflectedRelationBase
import ReflectedRequestComputability

-- The ground service records only the asked-for key. Supplying a terminal
-- ticket family discharges every warrant without imposing any clock law.
module For {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (home : Atom)
  (X : Type m) (point : Atom → X) (edge : ∀ a b → Edge a b → point a ≡ point b) where
  module O = ReflectedRelationBase.Over Atom Edge
  ground : O.Ground m
  ground = record { World = X ; Ticket = λ _ → Unit* ; policy = λ _ q → q
                  ; point = point ; edge = edge }
  module C = ReflectedRequestComputability.For Atom Edge ground
  module V = C.V
  module N = C.N
  module M = C.M
  open O.S

  -- The saved source telescope imports one policy provider. Its input
  -- is a term at the name type and its result type mentions that input.
  arg = name empty
  Δ = empty ▻ arg
  from : Key Δ
  from = atom home
  to : Key Δ
  to = use (N.cast (name-pull drop) var)
  required = reply (gate from to)
  provider = piT arg required
  Context = empty ▻ provider
  off = drop {a = provider}

  env₀ : M.Env Context
  env₀ = tt* , λ _ → tt*

  -- Each point contains a generated Cmd and coverage evidence for it.
  Archive = Σ[ x ∈ Key Context ] Σ[ c ∈ Cmd Context x (reply last) ] C.Raw.Covered c

  read : Archive → X
  read z = C.first (M.execute (fst (snd z)) env₀)
  start : Archive → X
  start z = M.val-key (fst z) env₀
  val = λ (k : Key Context) → M.val-key k env₀

  private module Issue (k : Key Context) where
    slot : Tm Context (pull arg off)
    slot = N.cast (sym (name-pull off)) (key k)
    route : Sub Context Δ
    route = comp (up off arg) (single slot)
    src = at from route
    dst = at to route
    fn : Tm Context (piT (pull arg off) (pull required (up off arg)))
    fn = N.cast (pi-pull arg required off) var
    instantiated : Tm Context (pull required route)
    instantiated = N.cast (ty-comp required (up off arg) (single slot)) (app fn slot)
    w : Tm Context (reply (gate src dst))
    w = N.cast (cong reply (gate-pull from to route))
               (N.cast (reply-pull (gate from to) route) instantiated)
    next = at dst (drop {a = reply dst})
    kid : N.Normal (Context ▻ reply dst) next
    kid = N.give (N.cast (reply-pull dst drop) var)
    norm : N.Normal Context src
    norm = N.ask dst w next kid

  abstract
    issue : Key Context → Archive
    issue k = Issue.src k , N.emit (Issue.norm k) , C.Raw.covers-output (Issue.norm k)

    constant-start : (k : Key Context) → start (issue k) ≡ point home
    constant-start k = refl

    reads-key : (k : Key Context) → read (issue k) ≡ val k
    reads-key k = sym (V.cast-value (name-pull drop) var (M.env (Issue.route k) env₀))
                ∙ sym (V.cast-value (sym (name-pull off)) (key k) env₀)

  module Section (designate : X → Key Context) (correct : (y : X) → val (designate y) ≡ y) where
    write : X → Archive
    write y = issue (designate y)
    retract : (y : X) → read (write y) ≡ y
    retract y = reads-key (designate y) ∙ correct y

    -- The input space embeds into the covered command archives up to
    -- retraction. Higher paths and iterated equalities are observable.
    required-level : ∀ n → isOfHLevel n Archive → isOfHLevel n X
    required-level n = isOfHLevelRetract n write read retract

-- Even without adjoining any new conversions between names, the name
-- parameter itself may be a higher type. The archive retains its level.
module Pointed {ℓ} (X : Type ℓ) (home : X) where
  module G = For X _≡_ home X (λ x → x) (λ _ _ p → p)
  module R = G.Section G.O.S.atom (λ _ → refl)
  open R public using (write; retract; required-level)
