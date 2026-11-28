{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchGrantGrowth where

open import Cubical.Foundations.Prelude
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationPermission as Grant
import GenerativeObservationGrowth as Growth
import GenerativeBranchSource as B
import GenerativeBranchRun

-- Fix the received ordinary reply, its actual warrant and its complete
-- lexical environment. A new installation can still extend the grants
-- of the named read that decides whether to issue another demand.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module S = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; subject; object; enter; module Installed)

  module Vat (chart : K → Addr → S.M.Paid → Grant.Chart ℓ) where
    table = Grant.install Addr K T Answers chart
    private module Prog = S.Installed table using (route; module P)
    private module Grown = Growth.Model.Vat Addr K T Answers chart using (module Branches)

    module At {Γ} {s : G.Tel Γ} (head : O.Operand s) (e : S.Environment s)
        (token : T) (warrant : Answers (S.object head e) token) (cut : K)
        (a : Addr) (d : O.Operand (B.reply-scope s head)) (yes no : B.Ways Addr s head) where
      private
        paid = S.subject d (S.enter head e token warrant)
        left = Prog.route head yes e token warrant cut
        right = Prog.route head no e token warrant cut

      open Grown.Branches cut a paid left right public using (pending; resume; Tail; complete-runs; module Post; module Coverage)

      -- The pushout's tails are those of the original authored syntax.
      -- Every ordinary reply and every later inspection belongs to them.
      issued : Prog.route head (B.inspect a d yes no) e token warrant cut ≡ pending
      issued = refl
