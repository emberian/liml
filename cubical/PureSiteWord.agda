{-# OPTIONS --cubical --safe --guardedness #-}
module PureSiteWord where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; _∷_; []; _++_)
open import Cubical.Data.Unit.Base using (tt)
import TwoPort as Port
import DependentSyntax
import PureConversionChains
import PresentedPureConversion
import PureNormalizedRoutes

-- The order and Boolean polarity are the equations of HOL4 port_step and
-- port_walk. Method 22 receives these booleans as clock fields and returns
-- rq_clock_code with its leading terminator bit; an idle occupies one slot.
switch : Bool → Bool → Bool
switch false b = b
switch true b = not b

walk : List Bool → Bool → Bool
walk [] b = b
walk (s ∷ ss) b = walk ss (switch s b)

invol : (s b : Bool) → switch s (switch s b) ≡ b
invol false b = refl
invol true b = notnot b

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  module C = PureConversionChains.Normalization X F
  module P = PresentedPureConversion.Present X F
  module T = ConvTree
  private variable G : Type ℓ

  -- The clock in PureConversionForms interprets an outer reindex as the
  -- port swap. Any primitive at the root receives an idle event.
  private
    bits : T.Algebra (λ _ → Bool)
    T.Algebra.unit-case bits _ = false
    T.Algebra.inv-case bits _ _ = false
    T.Algebra.seq-case bits _ _ _ _ = false
    T.Algebra.primitive-case bits _ = false
    T.Algebra.sub-case bits _ _ _ = true

    SeenTrue : (b : Bool) → C.Seen b → b ≡ true
    SeenTrue true _ = refl
    SeenTrue false ()

    bit-sound : T.Motive ℓ-zero
    bit-sound {i = G , A} e = (h : C.Source.forward e ≡ true) (b : Bool) →
      subst Port.Address (cong P.site-clock (P.edge e h)) b ≡ switch (T.fold bits e) b

    proof : T.Algebra bit-sound
    T.Algebra.unit-case proof _ h b = refl
    T.Algebra.inv-case proof _ _ h b = refl
    T.Algebra.seq-case proof _ _ _ _ h b = refl
    T.Algebra.primitive-case proof _ h b = refl
    T.Algebra.sub-case proof _ _ _ h b = Port.rename b

  module In {G : Type ℓ} (A : Fam G) where
    V = C.Node G A
    R : V → V → Type (ℓ-suc ℓ)
    R = C.Relation
    vertex : V → P.Form A
    vertex v = P.node (snd v)

    event : ∀ {v w} → C.Sign R v w → Bool
    event (C.forward e) = T.fold bits (C.Edge.derivation e)
    event (C.backward e) = T.fold bits (C.Edge.derivation e)

    leg : ∀ {v w} → C.Sign R v w → vertex v ≡ vertex w
    leg (C.forward (C.rule e p)) = P.edge e (SeenTrue (C.Source.forward e) p)
    leg (C.backward (C.rule e p)) = sym (P.edge e (SeenTrue (C.Source.forward e) p))

    observe : ∀ {v w} → vertex v ≡ vertex w → Bool → Bool
    observe p b = subst (λ z → Port.Address (P.site-clock z)) p b

    single-correct : ∀ {v w} (s : C.Sign R v w) (b : Bool) →
                     observe (leg s) b ≡ switch (event s) b
    single-correct (C.forward (C.rule e p)) b =
      T.fold proof e (SeenTrue (C.Source.forward e) p) b
    single-correct (C.backward (C.rule e p)) b =
      cong (observe (sym seg)) (sym (T.fold proof e h (switch sw b) ∙ invol sw b))
      ∙ subst⁻Subst (λ z → Port.Address (P.site-clock z)) seg (switch sw b)
      where
      h = SeenTrue (C.Source.forward e) p
      seg = P.edge e h
      sw = T.fold bits e

    emit : ∀ {v w} → C.Walk R v w → List Bool
    emit C.nil = []
    emit (s C.▹ ss) = event s ∷ emit ss

    route : ∀ {v w} → C.Walk R v w → vertex v ≡ vertex w
    route C.nil = refl
    route (s C.▹ ss) = leg s ∙ route ss

    execute : ∀ {v w} (ss : C.Walk R v w) (b : Bool) →
              observe (route ss) b ≡ walk (emit ss) b
    execute C.nil b = refl
    execute (s C.▹ ss) b =
      substComposite (λ z → Port.Address (P.site-clock z)) (leg s) (route ss) b
      ∙ cong (observe (route ss)) (single-correct s b)
      ∙ execute ss (switch (event s) b)

    emit-append : ∀ {v w z} (p : C.Walk R v w) (q : C.Walk R w z) →
                  emit (C.append p q) ≡ emit p ++ emit q
    emit-append C.nil q = refl
    emit-append (s C.▹ p) q = cong (event s ∷_) (emit-append p q)

    read-leg : ∀ {v w} (s : C.Sign R v w) → P.present (C.quote-step s) ≡ leg s
    read-leg (C.forward (C.rule e p)) = P.generator-β e (SeenTrue (C.Source.forward e) p)
    read-leg (C.backward (C.rule e p)) = cong sym (P.generator-β e (SeenTrue (C.Source.forward e) p))

    read-route : ∀ {v w} (ss : C.Walk R v w) → P.present (C.readback ss) ≡ route ss
    read-route C.nil = refl
    read-route (s C.▹ ss) = cong₂ _∙_ (read-leg s) (read-route ss)

    readback-executes : ∀ {v w} (ss : C.Walk R v w) (b : Bool) →
      subst Port.Address (cong P.site-clock (P.present (C.readback ss))) b ≡ walk (emit ss) b
    readback-executes ss b = cong (λ p → observe p b) (read-route ss) ∙ execute ss b

    module Sites {u : Section A} (a : Tm G A u) where
      open C using (rule; forward; backward; nil; _▹_)
      start finish : V
      start = _ , inst (inst a ident) ident
      finish = _ , inst a ident

      root nested : C.Walk R start finish
      root = forward (rule (instId (inst a ident)) tt) ▹ nil
      nested = forward (rule (reindexConv ident (instId a)) tt) ▹ nil

      root-word : emit root ≡ false ∷ []
      root-word = refl
      nested-word : emit nested ≡ true ∷ []
      nested-word = refl

      distinct-words : emit root ≡ emit nested → ⊥
      distinct-words p = false≢true (cong head p)
        where
        head : List Bool → Bool
        head [] = false
        head (b ∷ _) = b

      -- Forward then backward is two observed events even when the
      -- port action is the identity. A log records both of the steps.
      round-trip : C.Walk R start start
      round-trip = forward e ▹ backward e ▹ nil
        where e = rule (reindexConv ident (instId a)) tt

      round-trip-word : emit round-trip ≡ true ∷ true ∷ []
      round-trip-word = refl
      round-trip-port : (b : Bool) → observe (route round-trip) b ≡ b
      round-trip-port b = execute round-trip b ∙ notnot b

  module Paths = PureNormalizedRoutes.At X F
  module N = Paths.N

  -- Start with the actual authored conversion, before normalization. The
  -- equality used here lives in the untruncated presentation of syntax.
  compile : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v} →
            Conv G a b → List Bool
  compile {A = A} e = In.emit A (N.flatten e)

  compile-correct : {A : Fam G} {u v : Section A} {a : Tm G A u} {b : Tm G A v}
    (e : Conv G a b) (initial : Bool) →
    subst Port.Address (cong P.site-clock (P.present e)) initial ≡ walk (compile e) initial
  compile-correct {A = A} e initial =
    cong (λ p → subst Port.Address (cong P.site-clock p) initial) (sym (Paths.preserve e))
    ∙ In.readback-executes A (N.flatten e) initial
