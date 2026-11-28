{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseProtocol where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥*; rec*)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Agda.Builtin.Nat using (_==_)
open import ReplyUniverse
open import ReplyUniverseTyping using (Formed; returnT; readT; splitT)
import ReplyUniverseTyping as T
import ResidentProtocol as RP

-- Closed observation by the numeric backend. The caller has exactly the
-- fields needed to finish, including zero fields on an immediate return.
finish : Program → Words → Words → Maybe (Addr × ℕ)
finish (yield A t) vs [] = just (address A vs , eval t vs)
finish (yield _ _) vs (_ ∷ _) = nothing
finish (read _ k) vs [] = nothing
finish (read _ k) vs (v ∷ xs) = finish k (v ∷ vs) xs
finish (branch a b p q) vs xs with eval a vs == eval b vs
... | true = finish p vs xs
... | false = finish q vs xs

module Model {e : Level} (J : ℕ → ℕ → ℕ → Type e) where
  module C = T.Cut J
  -- Checking support consults the current cut; it consumes no field.
  -- Only the field command changes the lexical register stack.
  data Op : Type where
    certify : Term → Op
    classify : Ty → Op
    supply : Ty → Op

  Answer : Words → Op → Type e
  Answer vs (certify t) = C.Supported t
  Answer vs (classify A) = C.SupportedTy A
  Answer vs (supply A) = C.Entry (address A vs)

  next : (vs : Words) (o : Op) → Answer vs o → Words
  next vs (certify _) _ = vs
  next vs (classify _) _ = vs
  next vs (supply A) (n , h) = n ∷ vs

  signature : RP.Signature ℓ-zero ℓ-zero e
  signature = record { World = Words ; Command = λ _ → Op ; Answer = Answer ; next = next }

  module P = RP.Protocol signature
  Result = Σ Addr C.Entry

  run : ∀ {Γ p} → Formed Γ p → (vs : Words) → C.Env Γ (registers vs) →
    P.Program (λ _ → Result) vs
  run (returnT {A = A} {t = t} wf d) vs E = P.call (classify A) λ _ → P.call (certify t) λ h →
    P.ret (address A vs , eval t vs , C.sound d (registers vs) E h)
  run (readT {A = A} wf k) vs E = P.call (classify A) λ _ → P.call (supply A) λ v →
    run k (fst v ∷ vs) (E , snd v)
  run (splitT {a = a} {b = b} _ _ p q) vs E with eval a vs == eval b vs
  ... | true = P.call (certify a) λ _ → P.call (certify b) λ _ → run p vs E
  ... | false = P.call (certify a) λ _ → P.call (certify b) λ _ → run q vs E

  fields : ∀ {j B vs} (p : P.Program {j} B vs) → P.Play p → Words
  fields (P.ret _) _ = []
  fields (P.call (certify _) k) (r , rest) = fields (k r) rest
  fields (P.call (classify _) k) (r , rest) = fields (k r) rest
  fields (P.call (supply _) k) (v , rest) = fst v ∷ fields (k v) rest

  end-registers : ∀ {j B vs} (p : P.Program {j} B vs) (ρ : P.Play p) → P.end p ρ ≡ push vs (fields p ρ)
  end-registers (P.ret _) _ = refl
  end-registers (P.call (certify _) k) (r , rest) = end-registers (k r) rest
  end-registers (P.call (classify _) k) (r , rest) = end-registers (k r) rest
  end-registers (P.call (supply _) k) (v , rest) = end-registers (k v) rest

  erase : Result → Addr × ℕ
  erase (a , n , _) = a , n

  readback : ∀ {Γ p} (d : Formed Γ p) (vs : Words) (E : C.Env Γ (registers vs)) →
    let machine = run d vs E in (ρ : P.Play machine) →
    finish p vs (fields machine ρ) ≡ just (erase (P.value machine ρ))
  readback (returnT wf d) vs E ρ = refl
  readback (readT wf k) vs E (t , (v , reason) , rest) = readback k (v ∷ vs) (E , reason) rest
  readback (splitT {a = a} {b = b} _ _ p q) vs E ρ with eval a vs == eval b vs
  ... | true = readback p vs E (snd (snd ρ))
  ... | false = readback q vs E (snd (snd ρ))

  -- Replaying words against an already typed machine asks the receiving cut
  -- for every selected proof. This index does not choose proofs or squash them.
  Reasons : ∀ {j B vs} (p : P.Program {j} B vs) → Words → Type e
  Reasons (P.ret _) [] = Unit*
  Reasons (P.ret _) (_ ∷ _) = ⊥*
  Reasons (P.call (certify t) k) xs = Σ[ h ∈ C.Supported t ] Reasons (k h) xs
  Reasons (P.call (classify A) k) xs = Σ[ h ∈ C.SupportedTy A ] Reasons (k h) xs
  Reasons (P.call (supply A) k) [] = ⊥*
  Reasons {vs = vs} (P.call (supply A) k) (v ∷ xs) =
    Σ[ h ∈ C.Evidence (address A vs) v ] Reasons (k (v , h)) xs

  keep : ∀ {j B vs} (p : P.Program {j} B vs) → (ρ : P.Play p) → Reasons p (fields p ρ)
  keep (P.ret _) _ = tt*
  keep (P.call (certify _) k) (h , ρ) = h , keep (k h) ρ
  keep (P.call (classify _) k) (h , ρ) = h , keep (k h) ρ
  keep (P.call (supply _) k) (v , ρ) = snd v , keep (k v) ρ

  replay : ∀ {j B vs} (p : P.Program {j} B vs) (xs : Words) → Reasons p xs → P.Play p
  replay (P.ret _) [] _ = tt*
  replay (P.ret _) (_ ∷ _) h = rec* h
  replay (P.call (certify t) k) xs (h , rest) = h , replay (k h) xs rest
  replay (P.call (classify A) k) xs (h , rest) = h , replay (k h) xs rest
  replay (P.call (supply _) k) [] h = rec* h
  replay (P.call (supply _) k) (v ∷ xs) (h , rest) = (v , h) , replay (k (v , h)) xs rest

  private
    pack : ∀ {j B vs} (p : P.Program {j} B vs) → P.Play p → Σ Words (Reasons p)
    pack p ρ = fields p ρ , keep p ρ

    restore-original : ∀ {j B vs} (p : P.Program {j} B vs) (ρ : P.Play p) →
      replay p (fields p ρ) (keep p ρ) ≡ ρ
    restore-original (P.ret _) ρ = refl
    restore-original (P.call (certify t) k) (h , ρ) i = h , restore-original (k h) ρ i
    restore-original (P.call (classify A) k) (h , ρ) i = h , restore-original (k h) ρ i
    restore-original (P.call (supply _) k) (v , ρ) i = v , restore-original (k v) ρ i

    reproduce : ∀ {j B vs} (p : P.Program {j} B vs) (xs : Words) (h : Reasons p xs) →
      pack p (replay p xs h) ≡ (xs , h)
    reproduce (P.ret _) [] h = refl
    reproduce (P.ret _) (_ ∷ _) h = rec* h
    reproduce (P.call (certify _) k) xs (h , rest) i = let z = reproduce (k h) xs rest i in fst z , h , snd z
    reproduce (P.call (classify _) k) xs (h , rest) i = let z = reproduce (k h) xs rest i in fst z , h , snd z
    reproduce (P.call (supply _) k) [] h = rec* h
    reproduce (P.call (supply _) k) (v ∷ xs) (h , rest) i =
      let z = reproduce (k (v , h)) xs rest i in (v ∷ fst z) , h , snd z

  complete : ∀ {j B vs} (p : P.Program {j} B vs) → P.Play p ≃ Σ Words (Reasons p)
  complete p = isoToEquiv (iso (pack p) (λ z → replay p (fst z) (snd z))
                               (λ z → reproduce p (fst z) (snd z)) (restore-original p))
