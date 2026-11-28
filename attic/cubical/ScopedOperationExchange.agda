{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationExchange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sum.Base using (inl; inr)
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationSource as Lex

-- These two declaration bodies are both written in S. A declaration whose
-- body calls the other operation has a different type and needs its actual
-- enclosing scope. The client may call either operation in any order.
module Independent {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) where

  module P = RP.Protocol S
  module A = O.One S a
  module B = O.One S b
  module AB = O.One (O.Extend S a) b
  module BA = O.One (O.Extend S b) a

  private variable
    i : Level
    R : P.World → Type i
    w : P.World

  exchange : AB.E.Program R w → BA.E.Program R w
  exchange (AB.E.ret v) = BA.E.ret v
  exchange (AB.E.call (inl (inl u)) k) = BA.E.call (inl (inl u)) (λ r → exchange (k r))
  exchange (AB.E.call (inl (inr x)) k) = BA.E.call (inr x) (λ r → exchange (k r))
  exchange (AB.E.call (inr y) k) = BA.E.call (inl (inr y)) (λ r → exchange (k r))

  private
    -- Eliminating a declaration from a program moved to the actual cut
    -- carries the interpreted program along that very path.
    module Push {S' : RP.Signature ℓ ℓ ℓ} (o : O.Operation (RP.Signature.World S'))
                (m : O.One.Method S' o) where
      module M = O.One S' o

      move-close : ∀ {i} {R : M.P.World → Type i} {x y} (p : x ≡ y) (t : M.E.Program R x) →
        M.close m (M.E.move p t) ≡ M.P.move p (M.close m t)
      move-close {R = R} p t = J (λ y p → M.close m (M.E.move p t) ≡ M.P.move p (M.close m t))
        (cong (M.close m) (substRefl {B = M.E.Program R} t) ∙ sym (substRefl {B = M.P.Program R} (M.close m t))) p

      splice : ∀ {i j} {D : M.P.World → Type i} {R : M.P.World → Type j}
        {w} (u : M.P.Program D w) (k : (z : M.P.World) → D z → M.E.Program R z) →
        M.close m (M.E.bind (M.weaken u) k) ≡ M.P.bind u (λ z s → M.close m (k z s))
      splice u k = M.close-bind m (M.weaken u) k ∙
        cong (λ t → M.P.bind t (λ z s → M.close m (k z s))) (M.close-weaken m u)

  module Methods (ma : A.Method) (mb : B.Method) where
    left : AB.E.Program R w → P.Program R w
    left t = A.close ma (AB.close (λ w y → A.weaken (mb w y)) t)
    right : BA.E.Program R w → P.Program R w
    right t = B.close mb (BA.close (λ w x → B.weaken (ma w x)) t)

    private
      module PA = Push {S' = S} a ma
      module PB = Push {S' = S} b mb

    independent-order : (t : AB.E.Program R w) → left t ≡ right (exchange t)
    independent-order (AB.E.ret v) = refl
    independent-order (AB.E.call (inl (inl u)) k) i =
      P.call u (λ v → independent-order (k v) i)
    independent-order {w = w} (AB.E.call (inl (inr x)) k) =
      cong (P.bind (ma w x)) (funExt λ z → funExt λ rr →
        cong (P.move (fst (snd rr))) (independent-order (k (z , rr))) ∙
        sym (PB.move-close (fst (snd rr)) (BA.close (λ w x → B.weaken (ma w x)) (exchange (k (z , rr)))))) ∙
      sym (PB.splice (ma w x) _)
    independent-order {w = w} (AB.E.call (inr y) k) =
      PA.splice (mb w y) _ ∙
      cong (P.bind (mb w y)) (funExt λ z → funExt λ rr →
        PA.move-close (fst (snd rr)) (AB.close (λ w y → A.weaken (mb w y)) (k (z , rr))) ∙
        cong (P.move (fst (snd rr))) (independent-order (k (z , rr))))

    -- A complete old receipt is sent to a receipt of the exchanged program.
    -- Its final value follows the dependent path of final worlds.
    module Receipt (t : AB.E.Program R w) (ρ : P.Play (left t)) where
      exchange-play = P.moved-play refl (independent-order t) ρ
      exchange-end = P.end-path refl (independent-order t) ρ
      exchange-result = P.value-path refl (independent-order t) ρ

module Symmetry {ℓ : Level} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) where
  module Forward = Independent S a b
  module Backward = Independent S b a

  roundtrip : ∀ {i} {R : Forward.P.World → Type i} {w} (t : Forward.AB.E.Program R w) →
    Backward.exchange (Forward.exchange t) ≡ t
  roundtrip (Forward.AB.E.ret v) = refl
  roundtrip (Forward.AB.E.call (inl (inl u)) k) i = Forward.AB.E.call (inl (inl u)) (λ r → roundtrip (k r) i)
  roundtrip (Forward.AB.E.call (inl (inr x)) k) i = Forward.AB.E.call (inl (inr x)) (λ r → roundtrip (k r) i)
  roundtrip (Forward.AB.E.call (inr y) k) i = Forward.AB.E.call (inr y) (λ r → roundtrip (k r) i)

exchange-equivalence : ∀ {ℓ i} (S : RP.Signature ℓ ℓ ℓ)
  (a b : O.Operation (RP.Signature.World S)) {R : RP.Signature.World S → Type i} {w} →
  RP.Protocol.Program (O.Extend (O.Extend S a) b) R w ≃
  RP.Protocol.Program (O.Extend (O.Extend S b) a) R w
exchange-equivalence S a b = isoToEquiv (iso (Independent.exchange S a b)
  (Independent.exchange S b a) (Symmetry.roundtrip S b a) (Symmetry.roundtrip S a b))

-- Both bodies are written before either declaration. To place the second
-- one under the first, shift its free commands through the new scope.
private
  module Nest {ℓ} (S : RP.Signature ℓ ℓ ℓ) (a b : O.Operation (RP.Signature.World S))
    (ma : Lex.Declaration.Method S a) (mb : Lex.Declaration.Method S b) where
    module I = Independent S a b
    module M = I.Methods (λ w x → Lex.compile (ma w x)) (λ w y → Lex.compile (mb w y))

    nested : ∀ {A w} → Lex.Source (O.Extend (O.Extend S a) b) A w → Lex.Source S A w
    nested t = Lex.declare a ma (Lex.declare b (λ w y → Lex.weaken a (mb w y)) t)

    compiles : ∀ {A w} (t : Lex.Source (O.Extend (O.Extend S a) b) A w) →
      Lex.compile (nested t) ≡ M.left (Lex.compile t)
    compiles t = cong (λ f → I.A.close (λ w x → Lex.compile (ma w x)) (I.AB.close f (Lex.compile t)))
      (funExt λ w → funExt λ y → Lex.CompileWeaken.compile-weaken S a (mb w y))

module SourceIndependent {ℓ} (S : RP.Signature ℓ ℓ ℓ) (a b : O.Operation (RP.Signature.World S)) where
  module I = Independent S a b
  private
    module R = Lex.Renaming (RP.Signature.World S)
    swap = R.transpose (Lex.row S) a b

  exchange : ∀ {A w} → Lex.Source (O.Extend (O.Extend S a) b) A w →
                        Lex.Source (O.Extend (O.Extend S b) a) A w
  exchange = R.rename swap

  private
    programs-agree : ∀ {i} {A : I.P.World → Type i} {w} (t : I.AB.E.Program A w) →
      R.rename-program swap t ≡ I.exchange t
    programs-agree (I.AB.E.ret v) = refl
    programs-agree (I.AB.E.call (inl (inl c)) k) i = I.BA.E.call (inl (inl c)) (λ r → programs-agree (k r) i)
    programs-agree (I.AB.E.call (inl (inr x)) k) i = I.BA.E.call (inr x) (λ r → programs-agree (k r) i)
    programs-agree (I.AB.E.call (inr y) k) i = I.BA.E.call (inl (inr y)) (λ r → programs-agree (k r) i)

  compile-exchange : ∀ {A w} (t : Lex.Source (O.Extend (O.Extend S a) b) A w) →
    Lex.compile (exchange t) ≡ I.exchange (Lex.compile t)
  compile-exchange t = R.sound swap t ∙ programs-agree (Lex.compile t)

  module Methods (ma : Lex.Declaration.Method S a) (mb : Lex.Declaration.Method S b) where
    private
      module M = I.Methods (λ w x → Lex.compile (ma w x)) (λ w y → Lex.compile (mb w y))
      module AB = Nest S a b ma mb
      module BA = Nest S b a mb ma

    open AB using () renaming (nested to left) public
    open BA using () renaming (nested to right) public

    -- The client can call either operation, issue ambient requests, or
    -- declare further operations inside its methods and reply branches.
    independent-order : ∀ {A w} (t : Lex.Source (O.Extend (O.Extend S a) b) A w) →
      Lex.compile (left t) ≡ Lex.compile (right (exchange t))
    independent-order t = AB.compiles t ∙ M.independent-order (Lex.compile t) ∙
      cong M.right (sym (compile-exchange t)) ∙ sym (BA.compiles (exchange t))

private
  module Reversal {ℓ} (W : Type ℓ) where
    open Lex.Renaming W
    open Lex using (Source; pure; ask; declare)
    open O using (Operation)
    open Row

    -- The same swap may occur below any number of later declarations.
    data Inverse : ∀ {R T} → Ren R T → Ren T R → Type (ℓ-suc ℓ) where
      swap : (R : Row) (a b : Operation W) → Inverse (transpose R a b) (transpose R b a)
      under : ∀ {R T} {f : Ren R T} {g : Ren T R} → Inverse f g → (o : Operation W) →
              Inverse (lift-ren f o) (lift-ren g o)

    -- A request label and its dependent continuation travel together.
    Node : ∀ {k} → Row → (W → Type k) → W → Type (ℓ-max ℓ k)
    Node R X w = Σ[ o ∈ Cmd R w ] ((v : Ans R w o) → X (dest R w o v))

    node : ∀ {i j R T w} {f : Ren R T} {g : Ren T R} (d : Inverse f g)
      {Y : W → Type i} {Z : W → Type j} (h : ∀ z → Y z → Z z)
      (o : Cmd R w) (k : (u : Ans R w o) → Y (dest R w o u)) →
      Path (Node R Z w)
        (send g (send f o) , resume g {P = Z} (send f o) (λ u → h _ (resume f {P = Y} o k u)))
        (o , λ u → h _ (k u))
    node (swap R a b) h (inl (inl o)) k = refl
    node (swap R a b) h (inl (inr x)) k = refl
    node (swap R a b) h (inr y) k = refl
    node (under d c) {Y} {Z} h (inl o) k i =
      let v = node d {Y} {Z} h o k i in inl (fst v) , snd v
    node (under d c) h (inr x) k = refl

    involutive : ∀ {R T A w} {f : Ren R T} {g : Ren T R} → Inverse f g →
      (p : Source (sig R) A w) → rename g (rename f p) ≡ p
    involutive d (pure x) = refl
    involutive {R} {T} {A} {f = f} {g} d (ask o k) =
      cong (λ v → ask (fst v) (snd v))
        (node d {Y = Source (sig T) A} {Z = Source (sig R) A}
          (λ _ → rename g) o (λ u → rename f (k u))) ∙
      cong (ask o) (funExt λ u → involutive d (k u))
    involutive d (declare o m p) i = declare o (λ w a → involutive d (m w a) i)
      (involutive (under d o) p i)

module SourceSymmetry {ℓ} (S : RP.Signature ℓ ℓ ℓ) (a b : O.Operation (RP.Signature.World S)) where
  private module Rev = Reversal (RP.Signature.World S)

  roundtrip : ∀ {A w} (t : Lex.Source (O.Extend (O.Extend S a) b) A w) →
    SourceIndependent.exchange S b a (SourceIndependent.exchange S a b t) ≡ t
  roundtrip = Rev.involutive (Rev.swap (Lex.row S) a b)

source-exchange-equivalence : ∀ {ℓ} (S : RP.Signature ℓ ℓ ℓ) (a b : O.Operation (RP.Signature.World S)) {A w} →
  Lex.Source (O.Extend (O.Extend S a) b) A w ≃ Lex.Source (O.Extend (O.Extend S b) a) A w
source-exchange-equivalence S a b = isoToEquiv (iso (SourceIndependent.exchange S a b)
  (SourceIndependent.exchange S b a) (SourceSymmetry.roundtrip S b a) (SourceSymmetry.roundtrip S a b))
