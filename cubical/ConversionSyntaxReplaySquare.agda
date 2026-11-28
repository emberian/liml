{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplaySquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrRetract; isPropΣ)
open import Cubical.Foundations.Path using (PathP→compPathL; Square→compPath; compPath→Square)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; pos; _+_; 0≢1-ℤ; isSetℤ)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as C
import ConversionSyntaxReflected as CS
import ConversionSyntaxRelation
import ReflectedRelationBase as RB
import ReflectedRelations
import RelationalPlay

module O = RB.Over Unit (λ _ _ → Unit)
module Syn = O.S

-- A ticket is a point of the integer helix at the current clock. The
-- object-language edge denotes one turn; transported tickets increase by one.
ground : O.Ground ℓ-zero
ground = record { World = C.S¹ ; Ticket = C.helix ; policy = λ x _ → x
                ; point = λ _ → C.base ; edge = λ _ _ _ → C.loop }

identity : O.GroundRel ground ground ℓ-zero
identity = record { WorldR = _≡_
                  ; TicketR = λ p u v → PathP (λ i → C.helix (p i)) u v
                  ; policyR = λ p _ → p ; pointR = λ _ → refl ; edgeR = λ _ _ _ i → refl }

module R = CS.Source.Run Unit (λ _ _ → Unit) ground using (Op; query; travel; Response; advance; signature; run)
module J = ConversionSyntaxRelation.Over.For Unit (λ _ _ → Unit) ground ground identity
            using (Related; at-port; at-path; replyR; stepR; bridge)
module K = CS.Source Unit (λ _ _ → Unit) using (Code; returnᶜ; cross)
module M = O.Sem ground using (Env; El; val; val-key)

private
  -- The motive inspects both operations *before* eliminating their
  -- relation. This lets the eliminator compute under cubical transports.
  Face : ∀ {x y} {s : x ≡ y} (o : R.Op x) (u : R.Op y) → J.Related s o u → Type₀
  Face {s = s} (R.travel _ p) (R.travel _ q) e =
    Σ[ a ∈ J.replyR e tt* tt* ]
    Σ[ sq ∈ Square s (J.stepR {r = e} {v = tt*} {w = tt*} a) p q ]
      (J.at-path (J.stepR {r = e} {v = tt*} {w = tt*} a) sq ≡ e)
  Face (R.query _ _) _ e = Unit
  Face (R.travel _ _) (R.query _ _) e = Unit

  inspect-face : ∀ {x y} {s : x ≡ y} {o : R.Op x} {u : R.Op y}
                 (e : J.Related s o u) → Face o u e
  inspect-face (J.at-port _ _) = tt
  inspect-face (J.at-path d sq) = tt* , sq , refl

-- Decode an actual related travel command. Its successor witness is the
-- witness returned by the deployed relation's stepR on the two clock acks.
module Travel {x y x′ y′ : C.S¹} (s : x ≡ y) (p : x ≡ x′) (q : y ≡ y′) where
  Edge = J.Related s (R.travel x′ p) (R.travel y′ q)
  Edges = Σ[ d ∈ (x′ ≡ y′) ] Square s d p q

  ack : (e : Edge) → J.replyR e tt* tt*
  ack e = fst (inspect-face e)

  far : Edge → x′ ≡ y′
  far e = J.stepR {r = e} {v = tt*} {w = tt*} (ack e)

  side : (e : Edge) → Square s (far e) p q
  side e = fst (snd (inspect-face e))

  pack : Edges → Edge
  pack (d , sq) = J.at-path d sq

  unpack : Edge → Edges
  unpack e = far e , side e

  rebuild : (e : Edge) → pack (unpack e) ≡ e
  rebuild e = snd (snd (inspect-face e))

  corners : Edge ≃ Edges
  corners = isoToEquiv (iso unpack pack (λ _ → refl) rebuild)

  -- Fixing only the near edge leaves a contractible type of choices for
  -- the *pair* of far edge and filling square, even for higher worlds.
  unique : isContr Edge
  unique = isContrRetract unpack pack rebuild (isContrSinglP (λ i → p i ≡ q i) s)

  forced : (e : Edge) → sym p ∙ s ∙ q ≡ far e
  forced e = PathP→compPathL (side e)

  At : (d : x′ ≡ y′) → Type₀
  At d = Σ[ e ∈ Edge ] far e ≡ d

  boundary : {d : x′ ≡ y′} → At d → Square s d p q
  boundary (e , agree) = subst (λ d → Square s d p q) agree (side e)

-- For four loops at the base cut, matching the four winding numbers is
-- sufficient as well as necessary to reconstruct the related command.
module Loops (s p q d : C.ΩS¹) where
  module T = Travel s p q
  Balance = C.winding p + C.winding d ≡ C.winding s + C.winding q

  check : T.At d → Balance
  check evidence = sym (C.winding-hom p d) ∙ cong C.winding (Square→compPath (T.boundary evidence))
                   ∙ C.winding-hom s q

  repair : Balance → T.At d
  repair h = J.at-path d (compPath→Square commutes) , refl
    where
    commutes : p ∙ d ≡ s ∙ q
    commutes = sym (C.decodeEncode C.base (p ∙ d))
      ∙ cong C.intLoop (C.winding-hom p d ∙ h ∙ sym (C.winding-hom s q))
      ∙ C.decodeEncode C.base (s ∙ q)

  classify : T.At d ≃ Balance
  classify = propBiimpl→Equiv
    (isPropΣ (isContr→isProp T.unique) (λ e → C.isSetΩS¹ (T.far e) d))
    (isSetℤ _ _) check repair

module Single = Travel (refl {x = C.base}) refl C.loop

-- At their first and last cuts both fragments literally reside at base.
-- The explicit connection square moves the comparison witness by one turn.
carried : Single.Edge
carried = J.at-path C.loop (λ i j → C.loop (i ∧ j))

far-turn : (e : Single.Edge) → Single.far e ≡ C.loop
far-turn e = cong Single.far (isContr→isProp Single.unique e carried)

far-winding : (e : Single.Edge) → C.winding (Single.far e) ≡ pos 1
far-winding e = cong C.winding (far-turn e)

fixed-impossible : Single.At refl → ⊥
fixed-impossible (e , fixed) = 0≢1-ℤ (cong C.winding (sym fixed) ∙ far-winding e)

-- A real source continuation returns the ticket at the future name. It
-- can transport its archived ticket explicitly around the named key path.
origin : Syn.Key Syn.empty
origin = Syn.atom tt
Γ = Syn.empty Syn.▻ Syn.reply origin
γ : M.Env Γ
γ = tt* , pos 0
key : Syn.Key Γ
key = Syn.at origin Syn.drop
turn : key ≡ key
turn i = Syn.at (Syn.equate tt tt tt i) Syn.drop
result : Syn.Ty (Syn.names Γ)
result = Syn.reply Syn.last

private
  module Archive {Ξ : Syn.Con} (q : Syn.Key Ξ) {Ω : Syn.Con} (σ : Syn.Sub Ω Ξ)
                 (v : Syn.Tm Ω (Syn.pull (Syn.reply q) σ)) where
    namePath = Syn.reply-pull q σ
    abstract
      read : Syn.Tm Ω (Syn.reply (Syn.at q σ))
      read = subst (Syn.Tm Ω) namePath v

      read-value : (δ : M.Env Ω) → M.val read δ ≡ M.val v δ
      read-value δ i = M.val (subst-filler (Syn.Tm Ω) namePath v (~ i)) δ

  module Saved = Archive origin {Ω = Γ} Syn.drop Syn.var

  module AtCut {Ω : Syn.Con} (q : Syn.Key Ω) (v : Syn.Tm Ω (Syn.reply q)) where
    first = cong Syn.reply (sym (Syn.last-plug q))
    staged = subst (Syn.Tm Ω) first v
    second = sym (Syn.reply-pull Syn.last (Syn.plug q))

    abstract
      value : Syn.Tm Ω (Syn.pull (Syn.reply Syn.last) (Syn.plug q))
      value = subst (Syn.Tm Ω) second staged

      reads : (δ : M.Env Ω) → M.val value δ ≡ M.val v δ
      reads δ = sym ((λ i → M.val (subst-filler (Syn.Tm Ω) first v i) δ) ∙
                     (λ i → M.val (subst-filler (Syn.Tm Ω) second staged i) δ))

  transported = subst (Syn.Tm Γ) (cong Syn.reply turn) Saved.read
  module Raw = AtCut key Saved.read
  module Moved = AtCut key transported

idle spun-pinned spun-carried : K.Code Γ key result
idle = K.cross key refl (K.returnᶜ Raw.value)
spun-pinned = K.cross key turn (K.returnᶜ Raw.value)
spun-carried = K.cross key turn (K.returnᶜ Moved.value)

module Pair = RelationalPlay.Between R.signature R.signature
module P = Pair.L using (Program; ret; call; Play; value)
module Ticket = Pair.Lifted J.bridge {A = C.helix} {D = C.helix}
                 (λ {x} {y} p a b → PathP (λ i → C.helix (p i)) a b)

module Pure = ReflectedRelations.Interpret.For Unit (λ _ _ → Unit) ground ground identity using (envR)
self : Pure.envR Γ γ γ
self = tt* , refl
module SourceResult = ConversionSyntaxRelation.Over.For.T Unit (λ _ _ → Unit) ground ground identity
                        result {γ} {γ} self using (ProgramR)

private
  reading = M.val Raw.value γ
  pinned-zero : reading ≡ pos 0
  pinned-zero = Raw.reads γ ∙ Saved.read-value γ

  moved : PathP (λ i → C.helix (C.loop i)) reading (M.val Moved.value γ)
  moved = toPathP (cong (subst C.helix C.loop) (Raw.reads γ)
    ∙ fromPathP (λ i → M.val (subst-filler (Syn.Tm Γ) (cong Syn.reply turn) Saved.read i) γ)
    ∙ sym (Moved.reads γ))

preserved : SourceResult.ProgramR refl (R.run idle γ) (R.run spun-carried γ)
preserved = Ticket.callR carried (λ _ _ _ → Ticket.retR moved)

-- Reading the source executions themselves exposes the two coordinates.
idle-zero : (ρ : P.Play (R.run idle γ)) → P.value (R.run idle γ) ρ ≡ pos 0
idle-zero _ = pinned-zero

pinned-keeps-zero : (ρ : P.Play (R.run spun-pinned γ)) → P.value (R.run spun-pinned γ) ρ ≡ pos 0
pinned-keeps-zero _ = pinned-zero

carried-one : (ρ : P.Play (R.run spun-carried γ)) → P.value (R.run spun-carried γ) ρ ≡ pos 1
carried-one _ = sym (fromPathP moved) ∙ cong (subst C.helix C.loop) pinned-zero

-- The endpoint witness is forced even if a comparison author leaves it
-- open. A pinned continuation must now exhibit a path from ticket zero
-- back to itself over the positive turn, which the helix excludes.
private
  View : ∀ {x y} (s : x ≡ y) → P.Program C.helix x → P.Program C.helix y → Type₀
  View s (P.ret u) (P.ret v) = PathP (λ i → C.helix (s i)) u v
  View s (P.call c f) (P.call b g) =
    Σ[ e ∈ J.Related s c b ] ((v : R.Response _ c) (w : R.Response _ b) (t : J.replyR e v w) →
       Ticket.ProgramR (J.stepR {r = e} {v = v} {w = w} t) (f v) (g w))
  View s (P.ret _) (P.call _ _) = Unit
  View s (P.call _ _) (P.ret _) = Unit

  view : ∀ {x y} {s : x ≡ y} {p q} → Ticket.ProgramR s p q → View s p q
  view (Ticket.retR h) = h
  view (Ticket.callR e k) = e , k

  rejects : (d : C.ΩS¹) → d ≡ C.loop → PathP (λ i → C.helix (d i)) reading reading → ⊥
  rejects d becomes h = 0≢1-ℤ (sym (cong (subst C.helix C.loop) (sym pinned-zero) ∙
      sym (cong (λ e → subst C.helix e reading) becomes) ∙ fromPathP h ∙ pinned-zero))

pinned-rejected : SourceResult.ProgramR refl (R.run idle γ) (R.run spun-pinned γ) → ⊥
pinned-rejected compare = rejects (Single.far e) (far-turn e) (view (k tt* tt* (Single.ack e)))
  where
  e = fst (view compare)
  k = snd (view compare)
