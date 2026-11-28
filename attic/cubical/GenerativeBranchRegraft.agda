{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeBranchSource as B
import GenerativeBranchRun
import GenerativeBranchSubstitution

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module S = GenerativeBranchRun.Model Addr K T Answers using (module M; object; enter; Environment; supply; subject; module Installed)
    module Map = GenerativeBranchSubstitution.Model Addr K T Answers using (Tracks; module Tracks; operand; under; output)
  open Map using (Tracks) public

  module Head {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
      (receiver : S.Environment u) (captured : S.Environment s) (m : Tracks s u σ fit receiver captured)
      (p : O.Operand s) where
    new = O.Substitution.operand σ fit p
    edge : S.subject new receiver ≡ S.subject p captured
    edge = Map.operand σ fit m p
    key = cong fst edge

    -- Payment of one input lifts the map through the *received*
    -- reply slot. Each earlier lexical obligation is already tracked.
    module Under (t : T) {w₀ : Answers (S.object new receiver) t} {w₁ : Answers (S.object p captured) t}
        (reply : PathP (λ i → Answers (key i) t) w₀ w₁) where
      old = G.reply (O.Operand.key p)
      fit′ = Z.liftSub {T = s} {U = u} {θ = σ} {A = old} fit
      move : O.Operand (B.reply-scope s p) → O.Operand (B.reply-scope u new)
      move = O.Substitution.operand {s = B.reply-scope s p} {u = B.reply-scope u new} (L.liftS σ) fit′
      private
        m′ : Tracks (B.reply-scope s p) (B.reply-scope u new) (L.liftS σ) fit′
          (S.enter new receiver t w₀) (S.enter p captured t w₁)
        m′ = Map.under σ fit m old t reply
      payment : (d : O.Operand (B.reply-scope s p)) →
        S.subject (move d) (S.enter new receiver t w₀) ≡ S.subject d (S.enter p captured t w₁)
      payment = Map.operand (L.liftS σ) fit′ m′

  module Installed (table : S.M.Installation) where
    private module R = S.Installed table using (Resident; run; route; module P; module VM)

    mutual
      -- The tracked map acts on every checked source operand before
      -- execution. It carries the same licensed branches even when
      -- their numbers of future demands differ.
      regraft : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
        (receiver : S.Environment u) (captured : S.Environment s) (m : Tracks s u σ fit receiver captured)
        (b : B.Block Addr s) {c c′ : K} (clock : c ≡ c′) →
        PathP (λ i → R.Resident (clock i))
          (R.run (B.reindex σ fit b) receiver c) (R.run b captured c′)
      regraft σ fit receiver captured m (B.demand p r) clock i = R.P.call (S.M.request (H.edge i))
        λ { (t , w) → callback t i w }
        where
        module H = Head σ fit receiver captured m p
        callback : (t : T) → PathP (λ j → Answers (H.key j) t → R.Resident (H.key j))
          (λ w → R.route H.new (B.reindexWays σ fit p r) receiver t w (H.key i0))
          (λ w → R.route p r captured t w (H.key i1))
        callback t = funExtNonDep {A = λ j → Answers (H.key j) t} {B = λ j → R.Resident (H.key j)}
          (λ line → ways σ fit receiver captured m p t line r H.key)

      ways : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
        (receiver : S.Environment u) (captured : S.Environment s) (m : Tracks s u σ fit receiver captured)
        (p : O.Operand s) (t : T)
        {w₀ : Answers (S.object (O.Substitution.operand σ fit p) receiver) t}
        {w₁ : Answers (S.object p captured) t}
        (reply : PathP (λ i → Answers (Head.key σ fit receiver captured m p i) t) w₀ w₁)
        (r : B.Ways Addr s p) {c c′ : K} (clock : c ≡ c′) →
        PathP (λ i → R.Resident (clock i))
          (R.route (O.Substitution.operand σ fit p) (B.reindexWays σ fit p r) receiver t w₀ c)
          (R.route p r captured t w₁ c′)
      ways σ fit d e m p t reply (B.finish x) clock i = R.P.ret
        (Head.Under.payment σ fit d e m p t reply x i)
      ways {s = s} {u} σ fit d e m p t reply (B.follow x next) clock i =
        regraft (L.liftS (L.liftS σ)) (Q.output-fit {s = s} {t = u} {σ = σ} fit)
          (S.supply u d paid) (S.supply s e paid) (Map.output σ fit m paid) next clock i
        where paid = Head.Under.payment σ fit d e m p t reply x i
      ways σ fit d e m p t reply (B.inspect a x y n) clock i =
        R.P.call (S.M.read a paid) λ permit →
          R.VM.branch (S.M.Installation.observe table (clock i) a (paid .fst) (paid .snd .fst) (paid .snd .snd) permit)
            (ways σ fit d e m p t reply y clock i) (ways σ fit d e m p t reply n clock i)
        where paid = Head.Under.payment σ fit d e m p t reply x i
