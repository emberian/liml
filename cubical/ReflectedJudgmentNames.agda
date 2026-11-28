{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedJudgmentNames where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as Circle
import ReflectedIdentity
import ReflectedJudgments
import ReflectedWinding

module For {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ReflectedJudgments.Tower Atom Edge

  Inhabited = Σ Judgment Read

  -- In the successor alphabet, a conversion remembers its statement and
  -- both endpoints. A reflexive conversion therefore names an arbitrary
  -- inhabitant of the preceding syntax, including a conversion witness.
  label : Inhabited → Judgment
  label (j , u) = conversion j u u

  -- Total projection for proving the retraction. The default on other
  -- names makes no claim about their provenance.
  endpoint : Judgment → Inhabited
  endpoint (conversion j u v) = j , u
  endpoint _ = contexts , L.empty

  Name = Upper.Tm Upper.empty (Upper.name Upper.empty)

  write : Inhabited → Name
  write z = Upper.key (Upper.atom (label z))

  read-name : Name → Inhabited
  read-name t = endpoint (U.val t tt*)

  read-write : (z : Inhabited) → read-name (write z) ≡ z
  read-write z = refl

  -- Independent of the ambient telescope, the archive binds its own
  -- empty lexical context. Its observer uses the source splice operation.
  Archive : Upper.Con → Type ℓ
  Archive Γ = Upper.Tm Γ (Upper.codeT Upper.empty (Upper.name Upper.empty))

  pack : ∀ {Γ} → Inhabited → Archive Γ
  pack z = Upper.box Upper.empty (write z)

  unpack : ∀ {Γ} → Archive Γ →
    Upper.Tm Γ (Upper.pull (Upper.name Upper.empty) Upper.terminal)
  unpack c = Upper.splice c Upper.terminal

  unpack-pack : ∀ {Γ} (z : Inhabited) →
    unpack (pack {Γ} z) ≡ Upper.inst (write z) Upper.terminal
  unpack-pack z = Upper.beta-splice (write z) Upper.terminal

  read-label : ∀ {Γ} → U.Env Γ → Archive Γ → Judgment
  read-label γ c = U.val (unpack c) γ

  read : ∀ {Γ} → U.Env Γ → Archive Γ → Inhabited
  read γ c = endpoint (read-label γ c)

  read-pack : ∀ {Γ} (γ : U.Env Γ) (z : Inhabited) → read γ (pack z) ≡ z
  read-pack γ z = refl

  read-path : ∀ {Γ} (γ : U.Env Γ) {u v : Inhabited} (p : u ≡ v) →
    cong (read γ) (cong (pack {Γ}) p) ≡ p
  read-path γ p = refl

  read-square : ∀ {Γ} (γ : U.Env Γ) {u v : Inhabited} (p q : u ≡ v) →
    cong (pack {Γ}) p ≡ cong pack q → p ≡ q
  read-square γ p q = cong (cong (read γ))

  -- In the total judgment space a conversion may move its target.
  -- Unpinning the statement connects any two paths with the same endpoints.
  module Mobile {j : Judgment} (x : Read j) where
    payload : ∀ {y} → x ≡ y → Inhabited
    payload {y} p = conversion j x y , p

    from-identity : ∀ {y} (p : x ≡ y) → payload refl ≡ payload p
    from-identity p i = conversion j x (p i) , (λ k → p (i ∧ k))

    route : ∀ {y} (p q : x ≡ y) → payload p ≡ payload q
    route p q = sym (from-identity p) ∙ from-identity q

    raw-path : ∀ {Γ y} (p q : x ≡ y) → pack {Γ} (payload p) ≡ pack (payload q)
    raw-path p q = cong pack (route p q)

    drift : ∀ {y} (p q : x ≡ y) → conversion j x y ≡ conversion j x y
    drift p q = cong fst (route p q)

    carries : ∀ {y} (p q : x ≡ y) → PathP (λ i → Read (drift p q i)) p q
    carries p q i = snd (route p q i)

    stationary : ∀ {y} (p q : x ≡ y) → drift p q ≡ refl → p ≡ q
    stationary p q same = subst (λ d → PathP (λ i → Read (d i)) p q) same (carries p q)

  -- Recovering only a total-space equality allows the statement to move.
  -- Carry its identification with j to recover paths in the fixed fiber.
  -- The first equation certifies that the spliced name actually denotes
  -- the witness-bearing label, so a default projection cannot certify it.
  module At {Γ : Upper.Con} (γ : U.Env Γ) (j : Judgment) where
    Sealed = Σ[ c ∈ Archive Γ ]
      (read-label γ c ≡ label (read γ c)) × (fst (read γ c) ≡ j)

    save : Read j → Sealed
    save u = pack (j , u) , refl , refl

    recover : Sealed → Read j
    recover (c , named , p) = subst Read p (snd (read γ c))

    recover-save : (u : Read j) → recover (save u) ≡ u
    recover-save u = substRefl {B = Read} u

    statement : Archive Γ → Judgment
    statement c = fst (read γ c)

    FixedPath : (u v : Read j) → Type ℓ
    FixedPath u v = Σ[ r ∈ fst (save u) ≡ fst (save v) ] cong statement r ≡ refl

    keep : {u v : Read j} → u ≡ v → FixedPath u v
    keep p = cong (λ t → pack (j , t)) p , refl

    at-statement : {u v : Read j} → FixedPath u v → u ≡ v
    at-statement {u} {v} (r , h) =
      subst (λ d → PathP (λ i → Read (d i)) u v) h (λ i → snd (read γ (r i)))

    at-keep : {u v : Read j} (p : u ≡ v) → at-statement (keep p) ≡ p
    at-keep {u} {v} p = substRefl {B = λ (d : j ≡ j) → PathP (λ i → Read (d i)) u v} p

    reflect : {u v : Read j} → save u ≡ save v → u ≡ v
    reflect {u} {v} p = sym (recover-save u) ∙ cong recover p ∙ recover-save v

    reflect-square : {u v : Read j} (p q : u ≡ v) →
      cong save p ≡ cong save q → p ≡ q
    reflect-square p q h =
      transport (λ i → cong (λ u → recover-save u i) p ≡
                       cong (λ u → recover-save u i) q)
                (cong (cong recover) h)

  -- A model with empty reply fibers rules out deriving a ticket from
  -- the closed name alone, even when the lower judgment is inhabited.
  module Silent = Upper.Model Unit (λ _ → ⊥) (λ _ _ → tt)
                              (λ _ → tt) (λ _ _ _ → refl)

  no-ticket-at : ∀ {Γ} → Silent.Env Γ → (q : Upper.Key Γ) →
    Upper.Tm Γ (Upper.reply q) → ⊥
  no-ticket-at γ q t = Silent.val t γ

  no-closed-ticket : (j : Judgment) → Upper.Tm Upper.empty (quoted j) → ⊥
  no-closed-ticket j = no-ticket-at tt* (Upper.atom j)

  no-closed-redemption :
    ((j : Judgment) → At.Sealed {Upper.empty} tt* j → Upper.Tm Upper.empty (quoted j)) → ⊥
  no-closed-redemption redeem = no-closed-ticket contexts
    (redeem contexts (At.save {Upper.empty} tt* contexts L.empty))

-- For a single clock with a freely presented turn, two conversions can
-- have identical endpoints and different winding numbers. Their codes
-- still distinguish every integer at the same conversion statement.
module Clock where
  module T = ReflectedJudgments.Tower Unit (λ _ _ → Unit)
  module N = For Unit (λ _ _ → Unit)
  module W = ReflectedWinding.Routes (λ _ → Unit) T.L.empty tt*
  module Stored = N.At {T.Upper.empty} tt*
    (T.conversion (T.keys T.L.empty) W.origin W.origin)

  itinerary : ℤ → Stored.Sealed
  itinerary n = Stored.save (W.replay n)

  distinguish : ∀ {n m} → itinerary n ≡ itinerary m → n ≡ m
  distinguish {n} {m} h = W.same-replay {n} {m} (Stored.reflect h)

  module Loose = N.Mobile {T.keys T.L.empty} W.origin

  forget-statement : (n m : ℤ) → fst (itinerary n) ≡ fst (itinerary m)
  forget-statement n m = Loose.raw-path (W.replay n) (W.replay m)

  -- This applies to every path of raw boxes, including paths other than
  -- the one just constructed by varying the target endpoint.
  any-fixed-path : ∀ {n m} → Stored.FixedPath (W.replay n) (W.replay m) → n ≡ m
  any-fixed-path {n} {m} h = W.same-replay {n} {m} (Stored.at-statement h)

  stationary-implies-same-winding : ∀ {n m} →
    Loose.drift (W.replay n) (W.replay m) ≡ refl → n ≡ m
  stationary-implies-same-winding {n} {m} h =
    W.same-replay {n} {m} (Loose.stationary (W.replay n) (W.replay m) h)

  -- There is a second source representation: enact the clock conversion
  -- as a path between boxed key programs. Its endpoints are fixed by its
  -- upper path type, so its winding is observable directly.
  key-code : T.L.Key T.L.empty → N.Archive T.Upper.empty
  key-code q = N.pack (T.keys T.L.empty , q)

  run-turns : ℤ → key-code W.origin ≡ key-code W.origin
  run-turns n = cong key-code (W.replay n)

  clock-value : N.Inhabited → Circle.S¹
  clock-value (T.keys T.L.empty , q) = W.observe q
  clock-value _ = Circle.base

  degree : key-code W.origin ≡ key-code W.origin → ℤ
  degree p = Circle.winding (cong (λ c → clock-value (N.read tt* c)) p)

  degree-run : (n : ℤ) → degree (run-turns n) ≡ n
  degree-run = W.count-replay

  same-run : ∀ {m n} → run-turns m ≡ run-turns n → m ≡ n
  same-run {m} {n} h = sym (degree-run m) ∙ cong degree h ∙ degree-run n

  module I = ReflectedIdentity.Reflection T.Judgment _≡_
  module Decode = I.Read T.Judgment T.Read (λ x _ → x) (λ j → j) (λ _ _ e → e)

  Code = T.Upper.codeT {T.Upper.empty} T.Upper.empty (T.Upper.name T.Upper.empty)
  Turn = T.Upper.Tm T.Upper.empty (T.Upper.idT Code (key-code W.origin) (key-code W.origin))

  -- The route also has a representative at a single fixed *object-language*
  -- identity type. Read its winding in the tower's judgment model.
  turn-term : ℤ → Turn
  turn-term n = I.consume {Γ = T.Upper.empty} {a = Code}
                  {s = key-code W.origin} {t = key-code W.origin} (run-turns n)

  turn-term-is-internal : (n : ℤ) → turn-term n ≡ I.internal (run-turns n)
  turn-term-is-internal n = I.consume-is-internal (run-turns n)

  read-closure : T.U.El Code tt* → Circle.S¹
  read-closure c = clock-value (N.endpoint (T.U.Base.resume c tt*))

  read-turn : Turn → ℤ
  read-turn t = Circle.winding (cong read-closure (T.U.val t tt*))

  read-turn-term : (n : ℤ) → read-turn (turn-term n) ≡ n
  read-turn-term n = cong (λ p → Circle.winding (cong read-closure p))
    (Decode.received-exact {Γ = T.Upper.empty} {a = Code}
      {s = key-code W.origin} {t = key-code W.origin} (run-turns n) tt*) ∙ degree-run n
