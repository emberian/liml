{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayClock where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; _+_; _-_)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxReflected as C
import ConversionSyntaxReplay
import ReflectedParametricGrowth as Growth
import ReflectedWinding

module K = C.Source Unit (λ _ _ → Unit)
module S = K.O.S
module Clock = Growth.Clock
module W = ReflectedWinding.Closed

-- The first instrument supplies the *warrant* for the later editor.
-- The lexical output is indexed by the cut the instrument reaches.
guard : ∀ {Γ} → S.Key Γ → S.Key Γ
guard x = S.gate x x

Warrant : ∀ {Γ} → S.Key Γ → S.Ty Γ
Warrant x = S.reply (guard x)

origin : S.Key S.empty
origin = S.atom tt
Γ = S.empty S.▻ S.reply (S.gate origin (guard origin))
here : S.Key Γ
here = S.at origin S.drop
incoming = guard here
Δ = Γ S.▻ S.reply incoming
route : S.Key Δ
route = S.at here S.drop
b : S.Ty (S.names Γ)
b = Warrant S.last
Θ = S.names Γ S.▻ b
cut : S.Key Θ
cut = S.at S.last S.drop
result = S.bool (S.names Γ)

abstract
  cast : ∀ {Γ} {a b : S.Ty Γ} → a ≡ b → S.Tm Γ a → S.Tm Γ b
  cast {Γ} = subst (S.Tm Γ)

  cast-path : ∀ {Γ} {a b : S.Ty Γ} (e : a ≡ b) (v : S.Tm Γ a) →
              PathP (λ i → S.Tm Γ (e i)) v (cast e v)
  cast-path {Γ} = subst-filler (S.Tm Γ)

private
  instrument-permit : S.Tm Γ (S.reply (S.gate here incoming))
  instrument-permit = cast (cong (λ z → S.reply (S.gate here z)) (S.gate-pull origin origin S.drop))
    (cast (cong S.reply (S.gate-pull origin (guard origin) S.drop))
      (cast (S.reply-pull (S.gate origin (guard origin)) S.drop) S.var))

  ticket-proj = S.reply-pull (guard here) (S.drop {a = S.reply incoming})
  ticket-gate = cong S.reply (S.gate-pull here here (S.drop {a = S.reply incoming}))
  instrument-ticket : S.Tm Δ (Warrant route)
  instrument-ticket = cast ticket-gate (cast ticket-proj S.var)

  handoff-proj = S.reply-pull (guard S.last) (S.drop {a = b})
  handoff-gate = cong S.reply (S.gate-pull S.last S.last (S.drop {a = b}))
  editor-permit : S.Tm Θ (Warrant cut)
  editor-permit = cast handoff-gate (cast handoff-proj S.var)

  -- Repackage a local warrant in the result telescope. Each of these
  -- structural conversions denotes a constant family in any ground.
  p₁ = sym (cong Warrant (S.last-plug route))
  p₂ = sym (cong S.reply (S.gate-pull S.last S.last (S.plug route)))
  p₃ = sym (S.reply-pull (guard S.last) (S.plug route))
  liftΔ = S.lift-name (S.drop {a = S.reply incoming})
  p₄ = sym (cong (λ k → S.pull (Warrant k) (S.plug route)) (S.last-lift (S.drop {a = S.reply incoming})))
  p₅ = sym (cong (λ k → S.pull (S.reply k) (S.plug route)) (S.gate-pull S.last S.last liftΔ))
  p₆ = sym (cong (λ a → S.pull a (S.plug route)) (S.reply-pull (guard S.last) liftΔ))

  pack : S.Tm Δ (Warrant route) → S.Tm Δ (S.pull (S.pull b liftΔ) (S.plug route))
  pack v = cast p₆ (cast p₅ (cast p₄ (cast p₃ (cast p₂ (cast p₁ v)))))

turn : ℤ → route ≡ route
turn n = cong (λ k → S.at (S.at k S.drop) S.drop) (W.replay n)

carried : ℤ → S.Tm Δ (Warrant route)
carried n = cast (cong Warrant (turn n)) instrument-ticket

capture : ℤ → K.Code Γ here b
capture n = K.ask C.instrument incoming instrument-permit route
  (K.cross route (turn n) (K.returnᶜ (pack (carried n))))

-- The editor warrant is the lexical value at the reached cut. Its reply
-- is retained in the actual receipt even though the final value is false.
finish : K.Code Θ cut (S.pull result (S.lift-name (K.back b)))
finish = K.ask C.editor cut editor-permit (S.at cut S.drop)
  (K.returnᶜ (S.inst (S.inst (S.inst (S.bit false) (S.lift-name (K.back b)))
      (S.lift-name S.drop)) (S.plug (S.at cut S.drop))))

resident : ℤ → K.Code Γ here result
resident n = K.letᶜ b (capture n) finish

module At (F : Circle.S¹ → Type₀) where
  ground : K.O.Ground ℓ-zero
  ground = record { World = Circle.S¹ ; Ticket = F ; policy = λ _ q → q
                  ; point = λ _ → Circle.base ; edge = λ _ _ _ → Circle.loop }
  module R = K.Run ground using (Op; query; travel; run)
  module M = K.O.Sem ground using (Env; El; val; val-key)
  module P = K.Run.L.P ground using (Program; Play; call; ret; value)

  env : F Circle.base → M.Env Γ
  env w = tt* , w

  private
    step : ∀ {Θ} {a b : S.Ty Θ} (p : a ≡ b) (v : S.Tm Θ a) (δ : M.Env Θ) →
      PathP (λ i → M.El (p i) δ) (M.val v δ) (M.val (cast p v) δ)
    step p v δ i = M.val (cast-path p v i) δ

    pack-value : (t : S.Tm Δ (Warrant route)) (δ : M.Env Δ) → M.val (pack t) δ ≡ M.val t δ
    pack-value t δ = sym (step p₁ t δ ∙ step p₂ t₁ δ ∙ step p₃ t₂ δ ∙
                          step p₄ t₃ δ ∙ step p₅ t₄ δ ∙ step p₆ t₅ δ)
      where
      t₁ = cast p₁ t
      t₂ = cast p₂ t₁
      t₃ = cast p₃ t₂
      t₄ = cast p₄ t₃
      t₅ = cast p₅ t₄

    ticket-value : (seed v : F Circle.base) → M.val instrument-ticket (env seed , v) ≡ v
    ticket-value seed v = sym (step ticket-proj S.var δ ∙ step ticket-gate (cast ticket-proj S.var) δ)
      where δ = env seed , v

    handoff-value : (seed v : F Circle.base) → M.val editor-permit ((env seed , Circle.base) , v) ≡ v
    handoff-value seed v = sym (step handoff-proj S.var δ ∙ step handoff-gate (cast handoff-proj S.var) δ)
      where δ = (env seed , Circle.base) , v

    same-clock : (s : Circle.S¹) → M.val-key (W.embed s) tt* ≡ W.observe (W.embed s)
    same-clock Circle.base = refl
    same-clock (Circle.loop i) = refl

  instrument-value : (seed : F Circle.base) → M.val instrument-permit (env seed) ≡ seed
  instrument-value seed = sym (step p S.var δ ∙ step q (cast p S.var) δ ∙ step r (cast q (cast p S.var)) δ)
    where
    δ = env seed
    p = S.reply-pull (S.gate origin (guard origin)) S.drop
    q = cong S.reply (S.gate-pull origin (guard origin) S.drop)
    r = cong (λ z → S.reply (S.gate here z)) (S.gate-pull origin origin S.drop)

  visible-turn : (n : ℤ) (seed v : F Circle.base) → Circle.ΩS¹
  visible-turn n seed v = cong (λ q → M.val-key q (env seed , v)) (turn n)

  turn-readback : (n : ℤ) (seed v : F Circle.base) →
    visible-turn n seed v ≡ cong W.observe (W.replay n)
  turn-readback n seed v i j = same-clock (Circle.intLoop n j) i

  -- Extract every submitted warrant, including the one in the actual
  -- compiled editor operation. A travel acknowledgment carries no warrant.
  data Event : Type₀ where
    submit : C.Channel → (q : Circle.S¹) → F q → Event
    travel : (x y : Circle.S¹) → x ≡ y → Event

  open import Cubical.Data.List.Base using (List; []; _∷_)

  events : ∀ {a} {A : Circle.S¹ → Type a} {x} (p : P.Program A x) → P.Play p → List Event
  events (P.ret _) _ = []
  events (P.call (R.query tag (q , w , route)) k) (v , ρ) = submit tag q w ∷ events (k v) ρ
  events {x = x} (P.call (R.travel y path) k) (ack , ρ) = travel x y path ∷ events (k ack) ρ

  module Live (seed : F Circle.base) (n : ℤ) where
    installed = R.run (resident n) (env seed)

    received : F Circle.base → F Circle.base → P.Play installed
    received v u = v , tt* , u , tt*

    -- The return from the left side of the bind has its full dependent
    -- type at the reached cut; it is exactly the transported input ticket.
    carried-value : (v : F Circle.base) → M.val (carried n) (env seed , v) ≡
                                subst F (visible-turn n seed v) v
    carried-value v =
      sym (fromPathP {A = λ i → F (visible-turn n seed v i)}
            (step (cong Warrant (turn n)) instrument-ticket (env seed , v))) ∙
      cong (subst F (visible-turn n seed v)) (ticket-value seed v)

    handoff : (v : F Circle.base) →
      M.val editor-permit ((env seed , Circle.base) , M.val (pack (carried n)) (env seed , v)) ≡
      subst F (cong W.observe (W.replay n)) v
    handoff v = handoff-value seed _ ∙ pack-value (carried n) (env seed , v) ∙ carried-value v ∙
      cong (λ p → subst F p v) (turn-readback n seed v)

    trace : (v u : F Circle.base) → events installed (received v u) ≡
      submit C.instrument Circle.base seed ∷
      travel Circle.base Circle.base (cong W.observe (W.replay n)) ∷
      submit C.editor Circle.base (subst F (cong W.observe (W.replay n)) v) ∷ []
    trace v u i = submit C.instrument Circle.base (instrument-value seed i) ∷
      travel Circle.base Circle.base (turn-readback n seed v i) ∷
      submit C.editor Circle.base (handoff v i) ∷ []

module Replay = ConversionSyntaxReplay.Source.Growth Unit (λ _ _ → Unit)
  Clock.Old (λ q → Circle.helix (Clock.reverse-clock q))
module Old = At Circle.helix
module Grown = At Clock.E.Grown

module Changed (seed n : ℤ) where
  module A = Old.Live seed n
  module D = Grown.Live (inl seed) n

  env-evidence : Replay.Core.envR Γ (Old.env seed) (Grown.env (inl seed))
  env-evidence = tt* , refl

  module Transfer = Replay.Runs (resident n) {Old.env seed} {Grown.env (inl seed)} env-evidence

  -- This explicit pairing follows both requests and the travel acknowledgment.
  inherited : (v u : ℤ) → Transfer.T.PlayR Transfer.comparison
    (A.received v u) (D.received (inl v) (inl u))
  inherited v u = refl , tt* , refl , tt*

  inherited-replay : (v u : ℤ) →
    Transfer.rerun (A.received v u) ≡ D.received (inl v) (inl u)
  inherited-replay v u = cong fst (Transfer.replay (A.received v u) .snd (_ , inherited v u))

  -- Both obligations identify the concrete first affected command. Growth
  -- can be encountered for the first time in the installed editor after an
  -- inherited instrument reply and a successful crossing.
  instrument-fresh : (v : ℤ) (u : Clock.E.Grown Circle.base) →
    Transfer.Coverage.FirstUnmatched Transfer.comparison (D.received (inr v) u)
  instrument-fresh v u = inl λ { (a , p) → Clock.E.fresh-has-no-predecessor {x = Circle.base} refl a v p }

  editor-fresh : (v u : ℤ) →
    Transfer.Coverage.FirstUnmatched Transfer.comparison (D.received (inl v) (inr u))
  editor-fresh v u = inr (Clock.E.unique-old-source {x = Circle.base} refl v ,
    inr (((tt* , tt*) , (λ _ → refl)) ,
    inl (λ { (a , p) → Clock.E.fresh-has-no-predecessor {x = Circle.base} refl a u p })))

  -- The editor receives these different warrants before it chooses its
  -- reply. This observation is made on the executed program's event list.
  open import Cubical.Data.List.Base using (List; []; _∷_)

  journal : Clock.E.Grown Circle.base → List Grown.Event
  journal w =
    Grown.submit C.instrument Circle.base (inl seed) ∷
    Grown.travel Circle.base Circle.base (cong W.observe (W.replay n)) ∷
    Grown.submit C.editor Circle.base w ∷ []

  old-warrant : (v : ℤ) (u : Clock.E.Grown Circle.base) →
    Grown.events D.installed (D.received (inl v) u) ≡ journal (inl (v + n))
  old-warrant v u = D.trace (inl v) u ∙ cong journal (Clock.old-winding n v)

  fresh-warrant : (v : ℤ) (u : Clock.E.Grown Circle.base) →
    Grown.events D.installed (D.received (inr v) u) ≡ journal (inr (v - n))
  fresh-warrant v u = D.trace (inr v) u ∙ cong journal (Clock.fresh-winding n v)
