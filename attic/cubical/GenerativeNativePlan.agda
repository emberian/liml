{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativePlan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
open import PureLambdaDiscrete using (varIndex)
import GenerativeTelescope as G
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
open Store using (module D; Slot; ticket; Row; row; store; identity; select; select-owned)
private module Meaning = Q.Model ℕ ℕ

-- A closure is either the independently supplied reply, or one captured
-- witness. The zero probe below chooses the closure at issue time. No
-- actual reply need exist, and zero is just one possible future reply.
data Action : Type where
  incoming : Action
  captured : ℕ → Action

record Plan : Type where
  constructor plan
  field key warrant destination : ℕ
        action : Action

answer : Action → ℕ → ℕ
answer incoming a = a
answer (captured t) _ = t

mode : ℕ → ℕ → Action
mode zero _ = incoming
mode (suc _) v = captured v

private
  capture : ℕ → ℕ → ℕ → Maybe Row → Maybe Plan
  capture addr w c nothing = nothing
  capture addr w c (just (row i dest t)) = just (plan addr w dest (mode c t))

  issue : List Slot → ℕ → ℕ → Maybe Row → Maybe Plan
  issue env d c nothing = nothing
  issue env d c (just (row id addr w)) =
    capture addr w c (select (ticket id addr 0 ∷ env) d c)

-- The pointwise HOL identity gf_compile_via_select presents its gf_compile
-- operation with these two selections. The zero is used only to learn what
-- a captured callback would return. For slot zero the runtime returns a.
compile : List Slot → ℕ → ℕ → ℕ → ℕ → Maybe Plan
compile env k p d c = issue env d c (select env k p)

private
  key-stable : ∀ {Γ} (ρ : D.Env Γ) (v : L.Var (Γ L.▻ L.ticket) L.key) (a : ℕ) →
    D.extend ρ 0 v ≡ D.extend ρ a v
  key-stable ρ (L.vs _) a = refl

  answer-agrees : ∀ {Γ} (ρ : D.Env Γ) (v : L.Var (Γ L.▻ L.ticket) L.ticket) (a : ℕ) →
    answer (mode (varIndex v) (D.extend ρ 0 v)) a ≡ D.extend ρ a v
  answer-agrees ρ L.vz a = refl
  answer-agrees ρ (L.vs v) a = refl

module Closed {Γ} {T : G.Tel Γ} (g : Q.Ground Γ) (valid : G.Valid T)
  (req : S.Request T) (ρ : D.Env Γ) where
  private module A = O.Lower g valid req
  private module N = Q.Slots (Q.lower g req)
  private module Src = S.Request req
  private module Sem = Meaning.SourceAt g req ρ

  env = store A.shape ρ
  id = identity A.shape N.key
  out-id = identity A.extended N.destination
  k = varIndex N.key
  p = varIndex N.permit
  d = varIndex N.destination
  c = varIndex N.callback

  read-permit : select env k p ≡ just (row id (ρ N.key) (ρ N.permit))
  read-permit = select-owned A.shape ρ N.key N.permit A.permit-owned

  read-callback : (a : ℕ) → select (ticket id (ρ N.key) a ∷ env) d c ≡
    just (row out-id (D.extend ρ a N.destination) (D.extend ρ a N.callback))
  read-callback a = select-owned A.extended (D.extend ρ a) N.destination N.callback A.callback-owned

  -- Both premises of gf_compile_complete, with the *authored source terms*
  -- as outputs. The incoming word is universally quantified after issue.
  selections : (a : ℕ) →
    (select env k p ≡ just (row id (D.eval Src.key ρ) (D.eval Src.permit ρ))) ×
    (select (ticket id (D.eval Src.key ρ) a ∷ env) d c ≡
      just (row out-id (D.eval Src.destination (D.extend ρ a)) (D.eval Src.callback (D.extend ρ a))))
  selections a =
    (read-permit ∙ cong₂ (λ k w → just (row id k w)) (sym Sem.key-agrees) (sym Sem.permit-agrees)) ,
    (cong (λ k → select (ticket id k a ∷ env) d c) Sem.key-agrees ∙ read-callback a
     ∙ cong₂ (λ k t → just (row out-id k t)) (sym (Sem.destination-agrees a)) (sym (Sem.callback-agrees a)))

  -- The same plan works for every later delivery; the proof selects it
  -- before quantifying over a, including for callbacks that echo a.
  resident : Plan
  resident = plan (ρ N.key) (ρ N.permit) (D.extend ρ 0 N.destination)
    (mode c (D.extend ρ 0 N.callback))

  compiles : compile env k p d c ≡ just resident
  compiles = cong (issue env d c) read-permit ∙ cong (capture (ρ N.key) (ρ N.permit) c) (read-callback 0)

  key-correct : Plan.key resident ≡ D.eval Src.key ρ
  key-correct = sym Sem.key-agrees

  warrant-correct : Plan.warrant resident ≡ D.eval Src.permit ρ
  warrant-correct = sym Sem.permit-agrees

  continuation-correct : (a : ℕ) →
    (Plan.destination resident ≡ D.eval Src.destination (D.extend ρ a)) ×
    (answer (Plan.action resident) a ≡ D.eval Src.callback (D.extend ρ a))
  continuation-correct a =
    (key-stable ρ N.destination a ∙ sym (Sem.destination-agrees a)) ,
    (answer-agrees ρ N.callback a ∙ sym (Sem.callback-agrees a))
