{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentProgramPaths where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import InternalOperationResident as Resident
import ScopedOperationSource as Lex
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import AuthoredPinnedBehavior as Pin
import AuthoredReceiptReadout as Read
import AuthoredResponseTree as T
import AuthoredResidentBehavior as B

open Resident.Example using (module M; module P; Wire)

private module Public = B.Readback (λ z → Read.read {z})

-- Every word tree denotes an actual program at the requested cut. The
-- public reader's canonical scalar representative uses a false badge.
-- Recovery below is needed only at leaves that execution can reach.
rebuild : (w : Bool) → T.Tree Wire (Maybe Read.Observation) → P.Program M.Receipt w
rebuild w (T.done x) = P.ret (Read.restore w x)
rebuild w (T.ask c ff ft tf tt) = P.call c λ
  { (false , lift false) → rebuild (fst c) ff
  ; (false , lift true)  → rebuild (fst c) ft
  ; (true , lift false)  → rebuild (fst c) tf
  ; (true , lift true)   → rebuild (fst c) tt }

private
  package : ∀ {w} → P.Program Pin.Pinned w → P.Program M.Receipt w
  package p = P.bind p (λ _ x → P.ret (Pin.forget x))

  recover-leaf : ∀ {w} (x : Pin.Pinned w) →
    Read.restore w (Read.read (Pin.forget x)) ≡ Pin.forget x
  recover-leaf (Pin.scalarAt k w a t b) = Read.restore-terminal F.scalar k w a t b
  recover-leaf (Pin.packetAt k w a t) = Read.restore-terminal F.packet k w a t false

  recover : ∀ {w} (p : P.Program Pin.Pinned w) → rebuild w (Public.normal (package p)) ≡ package p
  recover (P.ret x) = cong P.ret (recover-leaf x)
  recover (P.call c k) = cong (P.call c) (funExt λ
    { (false , lift false) → recover (k (false , lift false))
    ; (false , lift true)  → recover (k (false , lift true))
    ; (true , lift false)  → recover (k (true , lift false))
    ; (true , lift true)   → recover (k (true , lift true)) })

-- The input is the finite table for the producer. At each environment
-- and cut this section recovers the submitted, elaborated interaction
-- tree, using a path of actual dependent receipts at every reached leaf.
denote : ∀ {n} → B.Ambient.Code n → F.Env n → (w : Bool) → P.Program M.Receipt w
denote {n} table γ w = rebuild w (B.Ambient.decode {n} table γ w)

computes : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) →
  denote (B.Ambient.canonical p) γ w ≡ Lex.compile (El.Submission.source p γ w)
computes p γ w =
  cong (rebuild w) (B.Ambient.decodes p γ w) ∙
  cong (λ t → rebuild w (Public.normal t)) (sym (Pin.forget-exact p γ w)) ∙
  recover (Pin.pinned p γ w) ∙ Pin.forget-exact p γ w ∙ sym (El.Submission.exact p γ w)

Paths : ∀ {n} → F.Producer n → F.Producer n → Type
Paths p q = ∀ γ w → Lex.compile (El.Submission.source p γ w) ≡ Lex.compile (El.Submission.source q γ w)

from-code : ∀ {n} {p q : F.Producer n} → B.Ambient.canonical p ≡ B.Ambient.canonical q → Paths p q
from-code {n} {p} {q} eq γ w =
  sym (computes p γ w) ∙ cong (λ c → denote {n} c γ w) eq ∙ computes q γ w

to-code : ∀ {n} {p q : F.Producer n} → Paths p q → B.Ambient.canonical p ≡ B.Ambient.canonical q
to-code {p = p} {q} h = B.Ambient.code-complete {p = p} {q} λ γ w word →
  cong (λ p → Public.run p word) (sym (El.Submission.exact p γ w) ∙ h γ w ∙ El.Submission.exact q γ w)

-- This decides whether a family of program paths is inhabited. It leaves
-- intact all higher paths between different proofs of equality.
compare : ∀ {n} (p q : F.Producer n) → Paths p q ⊎ B.Ambient.Counter p q
compare p q with B.Ambient.compare-code p q
... | inl eq = inl (from-code {p = p} {q} eq)
... | inr witness = inr witness

decide : ∀ {n} (p q : F.Producer n) → Dec (Paths p q)
decide p q with compare p q
... | inl h = yes h
... | inr (γ , w , word , against) = no λ h → against
  (cong (λ t → Public.run t word) (sym (El.Submission.exact p γ w) ∙ h γ w ∙ El.Submission.exact q γ w))

-- The submitted producers really are path equal although a caller with a
-- fixed descriptor can read different badges after the very first reply.
badge-programs-equal : ∀ {n} → Paths (B.Badge.source {n} false) (B.Badge.source true)
badge-programs-equal {n} = from-code {p = B.Badge.source {n} false} {B.Badge.source true}
  (B.Ambient.code-complete {p = B.Badge.source {n} false} {B.Badge.source true} B.Badge.same-public)
