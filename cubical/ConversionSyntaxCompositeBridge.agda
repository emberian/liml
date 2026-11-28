{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompositeBridge where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import RelationalPlay

module Chain {w₀ c₀ r₀ w₁ c₁ r₁ w₂ c₂ r₂ e f}
  (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) (U : RP.Signature w₂ c₂ r₂)
  (B : RelationalPlay.Between.Bridge S T e) (C : RelationalPlay.Between.Bridge T U f) where
  module ST = RelationalPlay.Between S T using (Bridge; module Bridge; module Lifted)
  module TU = RelationalPlay.Between T U using (Bridge; module Bridge; module Lifted)
  module SU = RelationalPlay.Between S U using (Bridge; module Bridge; module Lifted)
  module L = RP.Protocol S using (World; Command; Answer; next; Program; ret; call; Play; end; value)
  module M = RP.Protocol T using (World; Command; Answer; next; Program; ret; call; Play; end; value)
  module R = RP.Protocol U using (World; Command; Answer; next; Program; ret; call; Play; end; value)
  module BC = ST.Bridge B
  module CD = TU.Bridge C

  bridge-level = ℓ-max w₁ (ℓ-max c₁ (ℓ-max r₁ (ℓ-max e f)))

  -- Each composite witness specifies what both constituent bridges saw
  -- in the middle execution. Record levels allow the five fibers to
  -- occupy different universes without wrapping the actual observations.
  record WorldR (x : L.World) (z : R.World) : Type bridge-level where
    constructor through
    field
      middle : M.World
      first : BC.WorldR x middle
      second : CD.WorldR middle z

  record CommandR {x z} (s : WorldR x z) (o : L.Command x) (u : R.Command z) : Type bridge-level where
    constructor via-command
    field
      middle : M.Command (WorldR.middle s)
      first : BC.CommandR (WorldR.first s) o middle
      second : CD.CommandR (WorldR.second s) middle u

  record AnswerR {x z} {s : WorldR x z} {o u} (h : CommandR s o u)
                 (v : L.Answer x o) (w : R.Answer z u) : Type bridge-level where
    constructor via-answer
    field
      middle : M.Answer (WorldR.middle s) (CommandR.middle h)
      first : BC.AnswerR (CommandR.first h) v middle
      second : CD.AnswerR (CommandR.second h) middle w

  bridge : SU.Bridge bridge-level
  SU.Bridge.WorldR bridge = WorldR
  SU.Bridge.CommandR bridge = CommandR
  SU.Bridge.AnswerR bridge = AnswerR
  SU.Bridge.nextR bridge {s = s} {o = h} (via-answer m b c) =
    through (M.next (WorldR.middle s) (CommandR.middle h) m)
      (BC.nextR {o = CommandR.first h} b) (CD.nextR {o = CommandR.second h} c)

  module Results {a d k b c} {A : L.World → Type a} {D : M.World → Type d} {E : R.World → Type k}
    (V01 : ∀ {x y} → BC.WorldR x y → A x → D y → Type b)
    (V12 : ∀ {y z} → CD.WorldR y z → D y → E z → Type c) where

    record ValueR {x z} (s : WorldR x z) (u : A x) (w : E z) : Type (ℓ-max d (ℓ-max b c)) where
      constructor via-value
      field
        middle : D (WorldR.middle s)
        first : V01 (WorldR.first s) u middle
        second : V12 (WorldR.second s) middle w

    module R01 = ST.Lifted B {A = A} {D = D} V01
    module R12 = TU.Lifted C {A = D} {D = E} V12
    module R02 = SU.Lifted bridge {A = A} {D = E} ValueR

    -- Expose the second witness by eliminating it at unrestricted indices.
    -- A caller that already knows the middle tree can use this view without
    -- requesting constructor injectivity from Cubical Agda's pattern matcher.
    data AtReturn {y z} (t : CD.WorldR y z) (m : D y) :
      (r : R.Program E z) → R12.ProgramR t (M.ret m) r → Type R12.program-level where
      ret-view : ∀ {w} (c : V12 t m w) → AtReturn t m (R.ret w) (R12.retR c)

    data AtCall {y z} (t : CD.WorldR y z) (o : M.Command y)
      (k : (v : M.Answer y o) → M.Program D (M.next y o v)) :
      (r : R.Program E z) → R12.ProgramR t (M.call o k) r → Type R12.program-level where
      call-view : ∀ {u j} (h : CD.CommandR t o u)
        (s : ∀ v w (b : CD.AnswerR h v w) → R12.ProgramR (CD.nextR {o = h} b) (k v) (j w))
        → AtCall t o k (R.call u j) (R12.callR h s)

    View : ∀ {y z} (t : CD.WorldR y z) (q : M.Program D y) (r : R.Program E z)
      → R12.ProgramR t q r → Type R12.program-level
    View t (M.ret m) r = AtReturn t m r
    View t (M.call o k) r = AtCall t o k r

    view : ∀ {y z} {t : CD.WorldR y z} {q r} (h : R12.ProgramR t q r) → View t q r h
    view (R12.retR c) = ret-view c
    view (R12.callR h s) = call-view h s

    fuse : ∀ {x y z} {s : BC.WorldR x y} {t : CD.WorldR y z}
      {p : L.Program A x} {q : M.Program D y} {r : R.Program E z}
      → R01.ProgramR s p q → R12.ProgramR t q r → R02.ProgramR (through y s t) p r
    fuse (R01.retR {u = v} b) h with view h
    ... | ret-view c = R02.retR (via-value v b c)
    fuse (R01.callR {d = o} b k) h with view h
    ... | call-view c j =
      R02.callR (via-command o b c)
        (λ { v w (via-answer u h i) → fuse (k v u h) (j u w i) })
