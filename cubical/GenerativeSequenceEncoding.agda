{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSequenceEncoding where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Maybe using (Maybe; just; nothing; just-inj; ¬nothing≡just)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeWireScope as Scope
import GenerativeObservationSource as S
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeSequenceReceipt as R
import GenerativeSequenceStream as Raw
open Raw using (Words)

-- User-defined method vocabularies remain possible. A deployed vat
-- gives each of its serializable names a numeric handle and a decoder.
record Names (Addr : Type) : Type where
  field
    label : Addr → ℕ
    lookup : ℕ → Maybe Addr
    known : (a : Addr) → lookup (label a) ≡ just a

record Operands : Type where
  field
    write : ∀ {Γ a} → L.Nf Γ a → Words
    read : (Γ : L.Ctx) (a : L.Ty) → Words → Maybe (L.Nf Γ a)
    round : ∀ {Γ a} (t : L.Nf Γ a) → read Γ a (write t) ≡ just t

private
  lift₂ : ∀ {A B C : Type} → (A → B → C) → Maybe A → Maybe B → Maybe C
  lift₂ f (just a) (just b) = just (f a b)
  lift₂ f _ _ = nothing

  lift₄ : ∀ {A B C D E : Type} → (A → B → C → D → E) →
    Maybe A → Maybe B → Maybe C → Maybe D → Maybe E
  lift₄ f (just a) (just b) (just c) (just d) = just (f a b c d)
  lift₄ f _ _ _ _ = nothing

  lift₁ : ∀ {A B : Type} → (A → B) → Maybe A → Maybe B
  lift₁ f (just a) = just (f a)
  lift₁ f nothing = nothing

module Using {Addr} (methods : Names Addr) (operands : Operands) where
  private
    module Op = Operands operands
    open Names methods

    putI : ∀ {Γ} → A.Input Γ → Raw.Operand
    putI (A.pair k t) = Op.write k , Op.write t

    getI : (Γ : L.Ctx) → Raw.Operand → Maybe (A.Input Γ)
    getI Γ (k , t) = lift₂ A.pair (Op.read Γ L.key k) (Op.read Γ L.ticket t)

    putT : ∀ {Γ} → A.Tree Addr Γ → Raw.Route
    putT (S.send p) = S.send (putI p)
    putT (S.inspect a p l r) = S.inspect (label a) (putI p) (putT l) (putT r)

    getT : (Γ : L.Ctx) → Raw.Route → Maybe (A.Tree Addr Γ)
    getT Γ (S.send p) = lift₁ S.send (getI Γ p)
    getT Γ (S.inspect a p l r) = lift₄ S.inspect (lookup a) (getI Γ p) (getT Γ l) (getT Γ r)

    putF : ∀ {Γ} → A.Frame Addr Γ → Raw.Frame
    putF (A.ask p r) = Raw.ask (putI p) (putT r)

    getF : (Γ : L.Ctx) → Raw.Frame → Maybe (A.Frame Addr Γ)
    getF Γ (Raw.ask p r) = lift₂ A.ask (getI Γ p) (getT (Γ L.▻ L.ticket) r)

    putS : ∀ {Γ} → R.Wire Addr Γ → Raw.Script
    putS (Q.finish f) = Q.finish (putF f)
    putS (Q.followed f t) = Q.followed (putF f) (putS t)

    getS : (Γ : L.Ctx) → Raw.Script → Maybe (R.Wire Addr Γ)
    getS Γ (Q.finish f) = lift₁ Q.finish (getF Γ f)
    getS Γ (Q.followed f t) = lift₂ Q.followed (getF Γ f) (getS (Q.result-arity Γ) t)

    validI : ∀ {Γ} (p : A.Input Γ) → getI Γ (putI p) ≡ just p
    validI (A.pair k t) i = lift₂ A.pair (Op.round k i) (Op.round t i)

    validT : ∀ {Γ} (r : A.Tree Addr Γ) → getT Γ (putT r) ≡ just r
    validT (S.send p) i = lift₁ S.send (validI p i)
    validT (S.inspect a p l r) i = lift₄ S.inspect (known a i) (validI p i) (validT l i) (validT r i)

    validF : ∀ {Γ} (f : A.Frame Addr Γ) → getF Γ (putF f) ≡ just f
    validF (A.ask p r) i = lift₂ A.ask (validI p i) (validT r i)

    validS : ∀ {Γ} (w : R.Wire Addr Γ) → getS Γ (putS w) ≡ just w
    validS (Q.finish f) i = lift₁ Q.finish (validF f i)
    validS (Q.followed f t) i = lift₂ Q.followed (validF f i) (validS t i)

    finish : (Γ : L.Ctx) → Maybe Raw.Script → Maybe (R.Wire Addr Γ)
    finish Γ (just s) = getS Γ s
    finish Γ nothing = nothing

  send : ∀ {Γ} → R.Wire Addr Γ → Words
  send w = Raw.encode (putS w)
  parse : (Γ : L.Ctx) → Words → Maybe (R.Wire Addr Γ)
  parse Γ ws = finish Γ (Raw.decode ws)
  round : ∀ {Γ} (w : R.Wire Addr Γ) → parse Γ (send w) ≡ just w
  round {Γ} w = cong (finish Γ) (Raw.round (putS w)) ∙ validS w

  Decoded : (Γ : L.Ctx) → Words → Type
  Decoded Γ ws = Σ[ w ∈ R.Wire Addr Γ ] send w ≡ ws

  unique : ∀ {Γ} {w w′ : R.Wire Addr Γ} → send w ≡ send w′ → w ≡ w′
  unique {Γ} {w} {w′} eq = just-inj w w′ (sym (round w) ∙ cong (parse Γ) eq ∙ round w′)

  -- A malformed or noncanonical stream refutes *all* decodes at the
  -- received arity. Unknown method numbers cannot be silently relabelled.
  decode : (Γ : L.Ctx) (ws : Words) → Dec (Decoded Γ ws)
  decode Γ ws = inspect (parse Γ ws) refl
    where
    recovered : (d : Decoded Γ ws) → parse Γ ws ≡ just (fst d)
    recovered (w , eq) = sym (cong (parse Γ) eq) ∙ round w
    inspect : (m : Maybe (R.Wire Addr Γ)) → parse Γ ws ≡ m → Dec (Decoded Γ ws)
    inspect nothing eq = no (λ d → ¬nothing≡just (sym eq ∙ recovered d))
    inspect (just w) eq with discreteList discreteℕ (send w) ws
    ... | yes exact = yes (w , exact)
    ... | no unequal = no (λ d → unequal (cong send (just-inj w (fst d) (sym eq ∙ recovered d)) ∙ snd d))

  Accepted : ∀ {Γ} → G.Tel Γ → Words → Type
  Accepted {Γ} s ws = Σ[ w ∈ R.Wire Addr Γ ] (send w ≡ ws) × R.Receipt s w

  accept : ∀ {Γ} {s : G.Tel Γ} → G.Valid s → (ws : Words) → Dec (Accepted s ws)
  accept {Γ} {s} v ws = Scope.checkUnique {emit = send {Γ}} ws (decode Γ ws)
    (λ w w′ → unique {w = w} {w′ = w′}) (R.Receipt s) (R.receive v)
