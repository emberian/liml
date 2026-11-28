{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedCommandRelations where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Sigma.Base using (_×_)
import ReflectedRelationBase as Base
import ReflectedRelations as Pure
import RelationalPlay

module Interpret {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = Base.Over Atom Edge
  module S = O.S

  module For {m} (L R : O.Ground m) (B : O.GroundRel L R m) where
    module Core = Pure.Interpret.For Atom Edge L R B
    module Left = O.Sem L
    module Right = O.Sem R
    module D = O.GroundRel B
    module Obs = RelationalPlay.Between Left.signature Right.signature

    -- At a call, the related request determines which tickets can be compared.
    -- Its warrant must already be related at the caller's actual policy.
    CommandR : ∀ {x y} → D.WorldR x y → Left.P.Command x → Right.P.Command y → Type m
    CommandR s (q , permit , route) (q′ , permit′ , route′) =
      Σ[ d ∈ D.WorldR q q′ ] (D.TicketR (D.policyR s d) permit permit′ ×
        ((v : O.Ground.Ticket L q) (u : O.Ground.Ticket R q′) →
          D.TicketR d v u → D.WorldR (route v) (route′ u)))

    bridge : Obs.Bridge m
    Obs.Bridge.WorldR bridge = D.WorldR
    Obs.Bridge.CommandR bridge = CommandR
    Obs.Bridge.AnswerR bridge o = D.TicketR (fst o)
    Obs.Bridge.nextR bridge {o = o} {v} {u} = snd (snd o) v u

    resultR : ∀ {Γ} (a : S.Ty (S.names Γ)) {γ δ} → Core.envR Γ γ δ →
      ∀ {x y} → D.WorldR x y → Left.El a (γ , x) → Right.El a (δ , y) → Type m
    resultR a {γ} {δ} e {x} {y} s = Core.El a (γ , x) (δ , y) (e , s)

    module Trace {Γ} (a : S.Ty (S.names Γ)) {γ δ} (e : Core.envR Γ γ δ) =
      Obs.Lifted bridge {A = λ x → Left.El a (γ , x)} {D = λ y → Right.El a (δ , y)}
        (resultR a {γ} {δ} e)

    executeR : ∀ {Γ x a} (c : S.Cmd Γ x a) {γ δ} (e : Core.envR Γ γ δ) →
      Trace.ProgramR a {γ} {δ} e (Core.KeyVal x γ δ e) (Left.execute c γ) (Right.execute c δ)
    executeR {a = a} (S.done t) {γ} {δ} e = T.retR (Core.Val t γ δ e)
      where module T = Trace a {γ} {δ} e
    executeR (S.branch flag l r) {γ} {δ} e with lower (Left.val flag γ) | lower (Right.val flag δ) | lower (Core.Val flag γ δ e)
    ... | .true | .true | Base.ttR = executeR l {γ} {δ} e
    ... | .false | .false | Base.ffR = executeR r {γ} {δ} e
    executeR {a = a} (S.call q permit route k) {γ} {δ} e =
      T.callR
        (Core.KeyVal q γ δ e , Core.Val permit γ δ e ,
          λ v u t → Core.KeyVal route (γ , v) (δ , u) (e , t))
        (λ v u t → executeR k {γ , v} {δ , u} (e , t))
      where module T = Trace a {γ} {δ} e
    executeR (S.branch-true l r i) {γ} {δ} e = executeR l {γ} {δ} e
    executeR (S.branch-false l r i) {γ} {δ} e = executeR r {γ} {δ} e

    module At {Γ} (x : S.Key Γ) (a : S.Ty (S.names Γ))
              (γ : Left.Env Γ) (δ : Right.Env Γ) (e : Core.envR Γ γ δ) where
      private module T = Trace a {γ} {δ} e

      -- A receipt includes the actual play on each side and the witnesses
      -- comparing exactly those replies. Different witnesses can survive.
      PairedPlay : S.Cmd Γ x a → Type m
      PairedPlay c = Σ[ ρ ∈ Left.P.Play (Left.execute c γ) ]
                     Σ[ τ ∈ Right.P.Play (Right.execute c δ) ]
                     T.PlayR (executeR c {γ} {δ} e) ρ τ

      Outcome : Type m
      Outcome = Σ[ u ∈ O.Ground.World L ] Σ[ v ∈ O.Ground.World R ]
                Σ[ s ∈ D.WorldR u v ]
                Σ[ l ∈ Left.El a (γ , u) ] Σ[ r ∈ Right.El a (δ , v) ]
                Core.El a (γ , u) (δ , v) (e , s) l r

      outcome : (c : S.Cmd Γ x a) → PairedPlay c → Outcome
      outcome c (ρ , τ , t) =
        Left.P.end (Left.execute c γ) ρ , Right.P.end (Right.execute c δ) τ ,
        T.endR {d = executeR c {γ} {δ} e} {ρ = ρ} {τ = τ} t ,
        Left.P.value (Left.execute c γ) ρ , Right.P.value (Right.execute c δ) τ ,
        T.valueR {d = executeR c {γ} {δ} e} {ρ = ρ} {τ = τ} t

      -- A key conversion acts on the clause's warrant, reply scope, route
      -- and continuation. Move both plays and their reply evidence along it.
      convert-play : ∀ {q q′} (p : q ≡ q′) (c : S.Clause x a q) →
        PairedPlay (S.assemble c) → PairedPlay (S.assemble (subst (S.Clause x a) p c))
      convert-play p c = subst PairedPlay (S.convert-call p c)

      convert-outcome : ∀ {q q′} (p : q ≡ q′) (c : S.Clause x a q) (t : PairedPlay (S.assemble c)) →
        outcome (S.assemble c) t ≡ outcome (S.assemble (subst (S.Clause x a) p c)) (convert-play p c t)
      convert-outcome p c t i = outcome (S.convert-call p c i) (subst-filler PairedPlay (S.convert-call p c) t i)

      -- Comparing two successive conversions requires comparing the clauses
      -- as well: the two orders of transport produce different indices.
      WithReceipt : S.Key Γ → Type (ℓ-max ℓ m)
      WithReceipt q = Σ[ c ∈ S.Clause x a q ] PairedPlay (S.assemble c)

      carry : ∀ {q q′} → q ≡ q′ → WithReceipt q → WithReceipt q′
      carry p (c , t) = subst (S.Clause x a) p c , convert-play p c t

      carry-path : ∀ {q q′} (p : q ≡ q′) (z : WithReceipt q) →
        PathP (λ i → WithReceipt (p i)) z (carry p z)
      carry-path p (c , t) i =
        subst-filler (S.Clause x a) p c i , subst-filler PairedPlay (S.convert-call p c) t i

      carry-compose : ∀ {q₀ q₁ q₂} (p : q₀ ≡ q₁) (r : q₁ ≡ q₂) (z : WithReceipt q₀) →
        carry (p ∙ r) z ≡ carry r (carry p z)
      carry-compose p r z =
        sym (fromPathP (carry-path (p ∙ r) z)) ∙ substComposite WithReceipt p r z ∙
        cong (subst WithReceipt r) (fromPathP (carry-path p z)) ∙ fromPathP (carry-path r (carry p z))
