{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxRelation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ReflectedRelationBase as B
import ReflectedCommandRelations
import ConversionSyntaxReflected as C
import RelationalPlay
import RelationalSequence

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Src = C.Source Atom Edge
  module O = B.Over Atom Edge
  module S = O.S
  module For {m} (G H : O.Ground m) (rel : O.GroundRel G H m) where
    module D = O.GroundRel rel
    module L = Src.Run G
    module R = Src.Run H
    module Old = ReflectedCommandRelations.Interpret.For Atom Edge G H rel
    module K = Old.Core
    module Pair = RelationalPlay.Between L.signature R.signature

    -- A change of clock must relate the entire path in the two runs.
    -- Agreement just on its endpoints cannot provide this square.
    data Related {x y} (s : D.WorldR x y) : L.Op x → R.Op y → Type m where
      at-port : ∀ {o u} (tag : C.Channel) → Old.CommandR s o u
        → Related s (L.query tag o) (R.query tag u)
      at-path : ∀ {x′ y′} {p : x ≡ x′} {q : y ≡ y′} (d : D.WorldR x′ y′)
        → PathP (λ i → D.WorldR (p i) (q i)) s d
        → Related s (L.travel x′ p) (R.travel y′ q)

    replyR : ∀ {x y} {s : D.WorldR x y} {o u} → Related s o u
      → L.Response x o → R.Response y u → Type m
    replyR (at-port tag witness) v w = D.TicketR (fst witness) v w
    replyR (at-path d square) _ _ = Unit*

    stepR : ∀ {x y} {s : D.WorldR x y} {o u} {r : Related s o u} {v w}
      → replyR r v w → D.WorldR (L.advance x o v) (R.advance y u w)
    stepR {r = at-port tag witness} {v} {w} = snd (snd witness) v w
    stepR {r = at-path d square} _ = d

    bridge : Pair.Bridge m
    Pair.Bridge.WorldR bridge = D.WorldR
    Pair.Bridge.CommandR bridge = Related
    Pair.Bridge.AnswerR bridge = replyR
    Pair.Bridge.nextR bridge {o = o} {v} {u} = stepR {r = o} {v = v} {w = u}

    module T {Γ} (a : S.Ty (S.names Γ)) {γ δ} (e : K.envR Γ γ δ) =
      Pair.Lifted bridge {A = λ x → L.M.El a (γ , x)} {D = λ y → R.M.El a (δ , y)} (Old.resultR a {γ} {δ} e)
    module Bind = RelationalSequence.Between.Chain L.signature R.signature bridge using (module With)

    fundamental : ∀ {Γ x a} (s : Src.Code Γ x a) {γ δ} (e : K.envR Γ γ δ)
      → T.ProgramR a {γ} {δ} e (K.KeyVal x γ δ e) (L.run s γ) (R.run s δ)
    fundamental {a = a} (Src.returnᶜ t) {γ} {δ} e = Z.retR (K.Val t γ δ e)
      where module Z = T a {γ} {δ} e
    fundamental (Src.inspect flag l r) {γ} {δ} e
      with lower (L.M.val flag γ) | lower (R.M.val flag δ) | lower (K.Val flag γ δ e)
    ... | .true | .true | B.ttR = fundamental l {γ} {δ} e
    ... | .false | .false | B.ffR = fundamental r {γ} {δ} e
    fundamental {a = a} (Src.ask tag q w r k) {γ} {δ} e =
      Z.callR (at-port tag
        (K.KeyVal q γ δ e , K.Val w γ δ e , λ v u t → K.KeyVal r (γ , v) (δ , u) (e , t)))
        (λ v u t → fundamental k {γ , v} {δ , u} (e , t))
      where module Z = T a {γ} {δ} e
    fundamental {a = a} (Src.cross y p k) {γ} {δ} e =
      Z.callR (at-path (K.KeyVal y γ δ e) (λ i → K.KeyVal (p i) γ δ e))
        (λ _ _ _ → fundamental k {γ} {δ} e)
      where module Z = T a {γ} {δ} e
    fundamental {a = a} (Src.letᶜ b s k) {γ} {δ} e =
      Chain.Sequence.bindR (λ {z} {z′} {d} {v} {w} r →
        fundamental k {(γ , z) , v} {(δ , z′) , w} ((e , d) , r)) (fundamental s {γ} {δ} e)
      where
      module Chain = Bind.With (Old.resultR b {γ} {δ} e) (Old.resultR a {γ} {δ} e)
        (λ z v → L.run k ((γ , z) , v)) (λ z w → R.run k ((δ , z) , w))
    fundamental (Src.yesᶜ t f i) {γ} {δ} e = fundamental t {γ} {δ} e
    fundamental (Src.noᶜ t f i) {γ} {δ} e = fundamental f {γ} {δ} e
