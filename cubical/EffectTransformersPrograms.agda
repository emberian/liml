{-# OPTIONS --cubical --safe --guardedness #-}
module EffectTransformersPrograms where

open import Cubical.Foundations.Prelude
import ResidentProtocol as RP
import EffectShape
import EffectTransformers as ET

module Clock {w c r v d e k : Level}
             (S : RP.Signature w c r) (T : RP.Signature v d e)
             (W : Type k) (from : RP.Signature.World S → W) (to : RP.Signature.World T → W)
             (x : RP.Signature.World S) (y : RP.Signature.World T) where
  private module L = EffectShape.For S
  private module R = EffectShape.For T

  source : ET.Container W L.level r
  ET.Container.Shape source = L.Shape x
  ET.Container.Pos source = L.Plays
  ET.Container.end source s u = from (L.End s u)

  target : ET.Container W R.level e
  ET.Container.Shape target = R.Shape y
  ET.Container.Pos target = R.Plays
  ET.Container.end target t v = to (R.End t v)

  module B = ET.Between source target
  open B using (Strategy) public

  -- A resident may rearrange the entire request tree. The result labels
  -- must come from the archived tree along a path in the observation clock.
  Input : ∀ {a} → (W → Type a) → Type _
  Input F = L.P.Program (λ z → F (from z)) x
  Output : ∀ {a} → (W → Type a) → Type _
  Output F = R.P.Program (λ z → F (to z)) y

  run : ∀ {a} → Strategy → (F : W → Type a) → Input F → Output F
  run m F p = R.unquote-tree {A = λ z → F (to z)} (B.execute m F (L.readback p))

  private
    package : ∀ {a} {F : W → Type a} (v : L.D (λ z → F (from z)) x) →
      L.readback (L.unquote-tree {A = λ z → F (from z)} v) ≡ v
    package {F = F} (s , k) = L.restore {A = λ z → F (from z)} s k

    unpack-map : ∀ {a b} {F : W → Type a} {G : W → Type b} (f : (z : W) → F z → G z)
      (v : L.D (λ z → F (from z)) x) →
      L.mapP (λ z → f (from z)) (L.unquote-tree {A = λ z → F (from z)} v) ≡
        L.unquote-tree {A = λ z → G (from z)} (L.mapD (λ z → f (from z)) v)
    unpack-map {F = F} {G} f v =
      sym (L.rebuild (L.mapP (λ z → f (from z)) (L.unquote-tree {A = λ z → F (from z)} v)))
      ∙ cong (L.unquote-tree {A = λ z → G (from z)})
          (L.natural (λ z → f (from z)) (L.unquote-tree {A = λ z → F (from z)} v)
          ∙ cong (L.mapD (λ z → f (from z))) (package {F = F} v))

  module Probe (h : Level) where
    module Q = B.Probe h
    open Q using (Family) public

    ProgramMap = (F : Family) → Input F → Output F
    Natural : ProgramMap → Type _
    Natural op = (F G : Family) (f : (z : W) → F z → G z) (p : Input F) →
      R.mapP (λ z → f (to z)) (op F p) ≡ op G (L.mapP (λ z → f (from z)) p)

    inspect : ProgramMap → Q.Action
    inspect op F v = R.readback (op F (L.unquote-tree {A = λ z → F (from z)} v))

    read : ProgramMap → Strategy
    read op = Q.read (inspect op)

    private
      inspect-natural : (op : ProgramMap) → Natural op → Q.Natural (inspect op)
      inspect-natural op law F G f v =
        sym (R.natural (λ z → f (to z)) (op F p)) ∙
        cong R.readback (law F G f p ∙ cong (op G) (unpack-map {F = F} {G = G} f v))
        where p = L.unquote-tree {A = λ z → F (from z)} v

    -- Replaying one symbolic invocation per source shape suffices to
    -- recover the whole transformed program in every result family.
    sound : (op : ProgramMap) → Natural op → (F : Family) (p : Input F) →
            run (read op) F p ≡ op F p
    sound op law F p = cong (R.unquote-tree {A = λ z → F (to z)})
                            (Q.sound (inspect op) (inspect-natural op law) F (L.readback p))
                     ∙ R.rebuild (op F (L.unquote-tree {A = λ z → F (from z)} (L.readback p)))
                     ∙ cong (op F) (L.rebuild p)

    recover : (m : Strategy) → read (run m) ≡ m
    recover m = cong Q.read (λ i F v → pass F v i) ∙ Q.recover m
      where
      pass : (F : Family) (v : L.D (λ z → F (from z)) x) →
        inspect (run m) F v ≡ B.execute m F v
      pass F v =
        R.restore {A = λ z → F (to z)} (fst shapeValue) (snd shapeValue)
        ∙ cong (B.execute m F) (package {F = F} v)
        where shapeValue = B.execute m F (L.readback (L.unquote-tree {A = λ z → F (from z)} v))

    compare : (f g : ProgramMap) → Natural f → Natural g → read f ≡ read g → f ≡ g
    compare f g lf lg p i F z = (sym (sound f lf F z) ∙ cong (λ m → run m F z) p ∙ sound g lg F z) i

    detect : (f g : ProgramMap) → ((F : Family) (p : Input F) → f F p ≡ g F p) → read f ≡ read g
    detect f g e = cong read (λ i F z → e F z i)

    execute-natural : (m : Strategy) → Natural (run m)
    execute-natural m F G f p =
      sym (R.rebuild (R.mapP (λ z → f (to z)) (run m F p))) ∙
      cong (R.unquote-tree {A = λ z → G (to z)})
        (R.natural (λ z → f (to z)) (run m F p)
        ∙ cong (R.mapD (λ z → f (to z))) (R.restore {A = λ z → F (to z)} (fst labels) (snd labels))
        ∙ Q.natural m F G f (L.readback p) ∙ cong (B.execute m G) (sym (L.natural (λ z → f (from z)) p)))
      where labels = B.execute m F (L.readback p)

module Across {w₁ c₁ r₁ w₂ c₂ r₂ w₃ c₃ r₃ k}
              (S : RP.Signature w₁ c₁ r₁) (T : RP.Signature w₂ c₂ r₂) (U : RP.Signature w₃ c₃ r₃)
              (W : Type k) (l : RP.Signature.World S → W) (m : RP.Signature.World T → W)
              (r : RP.Signature.World U → W) (x : RP.Signature.World S) (y : RP.Signature.World T)
              (z : RP.Signature.World U) where
  private module L = EffectShape.For S
  private module M = EffectShape.For T
  private module N = EffectShape.For U
  module First = Clock S T W l m x y
  module Then = Clock T U W m r y z
  module Both = Clock S U W l r x z
  private module K = ET.Composition First.source Then.source Then.target

  -- One compiled strategy executes a sequence of two program transports.
  -- Its backward map follows both receipt choices and composes their paths.
  chain : First.Strategy → Then.Strategy → Both.Strategy
  chain = K.compose

  executes-chain : (p : First.Strategy) (q : Then.Strategy) → ∀ {a} (F : W → Type a) (t : First.Input F) →
      Both.run (chain p q) F t ≡ Then.run q F (First.run p F t)
  executes-chain p q F t = cong (N.unquote-tree {A = λ w → F (r w)})
    (K.runs p q F (L.readback t) ∙ cong (Then.B.execute q F) (sym (M.restore {A = λ w → F (m w)} (fst mid) (snd mid))))
    where mid = First.B.execute p F (L.readback t)
