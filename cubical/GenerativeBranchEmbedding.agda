{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchEmbedding where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeSequenceRun
import GenerativeBranchSource as B
import GenerativeBranchRun

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module S = GenerativeSequenceRun.Model Addr K T Answers using (Environment; supply; module Installed)
  private module N = GenerativeBranchRun.Model Addr K T Answers using (subject; enter; object; module M; module Installed)

  module Installed (table : N.M.Installation) where
    private module Old = S.Installed table using (run)
    private module New = N.Installed table using (run; route; Resident; module P)
    private module VM = N.M.Installed table using (branch; route)
    private module P = New.P
    private module Install = N.M.Installation table

    private
      bind-branch : (b : Bool) {c : K} (p q : New.Resident c) (k : (x : K) → N.M.Paid → New.Resident x) →
        VM.branch b (P.bind p k) (P.bind q k) ≡ P.bind (VM.branch b p q) k
      bind-branch true p q k = refl
      bind-branch false p q k = refl

    module Turn {Γ} {s : G.Tel Γ} (head : O.Operand s) (e : S.Environment s)
      (t : T) (w : Answers (N.object head e) t) where
      private
        entered = N.enter head e t w
        runOld : O.Route Addr (B.reply-scope s head) → (c : K) → New.Resident c
        runOld r = VM.route r (fst entered) (snd entered)

      -- Grafting either a return or an arbitrary existing suffix into
      -- every paid leaf is exactly the protocol's dependent sequencing.
      graft : (leaf : O.Operand (B.reply-scope s head) → B.Ways Addr s head)
        (k : (x : K) → N.M.Paid → New.Resident x)
        (law : (p : O.Operand (B.reply-scope s head)) (c : K) →
          New.route head (leaf p) e t w c ≡ k c (N.subject p entered))
        (r : O.Route Addr (B.reply-scope s head)) (c : K) →
        New.route head (B.graft leaf r) e t w c ≡ P.bind (runOld r c) k
      graft leaf k law (O.send p) c = law p c
      graft leaf k law (O.inspect a p y n) c i = P.call (N.M.read a v) λ g →
        (cong₂ (VM.branch (bit g)) (graft leaf k law y c) (graft leaf k law n c) ∙
          bind-branch (bit g) (runOld y c) (runOld n c) k) i
        where
        v = N.subject p entered
        bit : Install.CanRead c a (v .fst) (v .snd .fst) (v .snd .snd) → Bool
        bit g = Install.observe c a (v .fst) (v .snd .fst) (v .snd .snd) g

    conservative : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : S.Environment s) (c : K) →
      New.run (B.embed src) e c ≡ Old.run src e c
    conservative (Q.finish (O.ask h r)) e c i = P.call (N.M.request (N.subject h e)) λ { (t , w) →
      (Turn.graft h e t w B.finish (λ _ → P.ret) (λ _ _ → refl) r (N.object h e) ∙
        P.bind-unit (VM.route r (fst (N.enter h e t w)) (snd (N.enter h e t w)) (N.object h e))) i }
    conservative {s = s} (Q.followed (O.ask h r) rest) e c i = P.call (N.M.request (N.subject h e)) λ { (t , w) →
      Turn.graft h e t w (λ p → B.follow p (B.embed rest)) (λ x v → Old.run rest (S.supply s e v) x)
        (λ p x → conservative rest (S.supply s e (N.subject p (N.enter h e t w))) x) r (N.object h e) i }
