{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherArchivePortal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionSyntaxHigherGraft as Graft
import ConversionSyntaxHigherArchive as Archive
import ReflectedRelationBase as Basis
import ConversionSyntaxHigherArchivePortalEmbedding as Embedding

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Models {m v} (G : Basis.Over.Ground Atom Edge m) (H : Basis.Over.Ground Atom Edge v) where
    module Old = Archive.Over.At Atom Edge G using
      (u; Prompt; result; program; Snapshot; module Snapshot; Receipt; reached; take; pack; Running; open-image;
       Base; Op; Value; actual; archive; running; saveᵒ; seenᵒ; resumeᵒ; packᵒ; module VM; module Tree;
       module T; module I; module Eval)
    module New = Archive.Over.At Atom Edge H using
      (u; Prompt; result; program; Snapshot; module Snapshot; Receipt; reached; take; pack; Running; open-image;
       Base; Op; Value; actual; archive; running; saveᵒ; seenᵒ; resumeᵒ; packᵒ; module VM; module Tree;
       module T; module I; module Eval)

    module Family (j : Old.Prompt) (k : New.Prompt) where
      module Base = Graft.Over.Models.Family.Base Atom Edge G H j k using (Bridge; module Bridge)

      module Compared {e z} (B : Base.Bridge e)
        (ValueR : ∀ {x y} → Base.Bridge.WorldR B x y → Old.result j x → New.result k y → Type z) where
        module BR = Graft.Over.Models.Family.Compared.BR Atom Edge G H j k B ValueR using (WorldR; CommandR)
        module Rel = Graft.Over.Models.Family.Compared.Rel Atom Edge G H j k B ValueR using (ProgramR; AnswerLifts)
        module X = Graft.Over.Models.Family.Compared.X Atom Edge G H j k B ValueR using (PrefixR; cutR)

        module At {w} (d : Rel.ProgramR w (Old.program j) (New.program k)) (n : ℕ) where
          module Q = Graft.Over.Models.Family.Compared.At Atom Edge G H j k B ValueR d n
            using (Graft; remaining; matched; recover; module Forward)
          u = ℓ-max Old.u (ℓ-max New.u (ℓ-max e z))

          record Checked : Type u where
            constructor checked
            field
              before : Old.Snapshot j n
              after  : New.Snapshot k n
              comparison : Q.Graft before after

          OldRun = Old.Running (Old.result j)
          NewRun = New.Running (New.result k)
          RunR : OldRun → NewRun → Type _
          RunR (x , p) (y , q) = Σ[ s ∈ BR.WorldR x y ] Rel.ProgramR s p q

          -- Opening each packed archive transports along its result-family
          -- identification. The heterogeneous relation follows both transports.
          opened : (a : Old.Snapshot j n) (b : New.Snapshot k n) → Q.Graft a b →
            RunR (Old.open-image (Old.pack j n refl a)) (New.open-image (New.pack k n refl b))
          opened a b h = transport
            (λ i → RunR (substRefl {B = Old.Running} old (~ i)) (substRefl {B = New.Running} new (~ i)))
            (X.cutR n d (Old.Snapshot.prefix a) (New.Snapshot.prefix b) (Q.matched {a} {b} h) ,
             Q.remaining {a} {b} h)
            where
            old = Old.reached j n (Old.Snapshot.prefix a) , Old.VM.resume (Old.Snapshot.machine a)
            new = New.reached k n (New.Snapshot.prefix b) , New.VM.resume (New.Snapshot.machine b)

          record Warrant : Type u where
            constructor warrant
            field
              answers : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f) (ans : Old.Tree.Answer x c) →
                isContr (Rel.AnswerLifts o ans)

          cross : Warrant → Old.Snapshot j n → Checked
          cross p a = checked a (Step.grow a) (Step.grows a)
            where module Step = Q.Forward (Warrant.answers p) using (grow; grows)

          module Forward (offer : ∀ {x y s c f} (o : BR.CommandR {x} {y} s c f)
              (ans : Old.Tree.Answer x c) → isContr (Rel.AnswerLifts o ans)) where
            module Growth = Q.Forward offer using (grow; grows)

            data Slot : Type u where
              old : Old.Base → Slot
              new : New.Base → Slot
              authority crossing : Slot

            module L = ConversionLambda.Over Slot
            open L using (ground; _⇒_)
            module O = Embedding.Between Old.Base Slot old using (sort; module Syntax; module Values)
            module N = Embedding.Between New.Base Slot new using (sort; module Syntax; module Values)

            OldArchive = ground (old (Old.archive j n))
            NewArchive = ground (new (New.archive k n))
            OldRunning = ground (old (Old.running (Old.result j)))
            NewRunning = ground (new (New.running (New.result k)))

            data Op : L.Sort → Type u where
              oldᵒ : ∀ {A} → Old.Op A → Op (O.sort A)
              newᵒ : ∀ {A} → New.Op A → Op (N.sort A)
              warrantᵒ : Warrant → Op (ground authority)
              carryᵒ : Op (ground authority ⇒ OldArchive ⇒ ground crossing)
              beforeᵒ : Op (ground crossing ⇒ OldArchive)
              afterᵒ : Op (ground crossing ⇒ NewArchive)
              certificateᵒ : Checked → Op (ground crossing)

            module T = L.Language Op
            module I = ConversionLambdaInterpretation.For Slot Op
            module OldCode = O.Syntax Old.Op Op oldᵒ using (term)
            module NewCode = N.Syntax New.Op Op newᵒ using (term)

            Value : Slot → Type u
            Value (old b) = Lift {j = u} (Old.Value b)
            Value (new b) = Lift {j = u} (New.Value b)
            Value authority = Warrant
            Value crossing = Checked

            module OV = O.Values Old.Op Op Old.Value Value (λ _ → iso lift lower (λ _ → refl) (λ _ → refl))
              using (up; env; exact)
            module NV = N.Values New.Op Op New.Value Value (λ _ → iso lift lower (λ _ → refl) (λ _ → refl))
              using (up; env; exact)

            actual : ∀ {A} → Op A → I.Val Value A
            actual (oldᵒ {A} c) = OV.up A (Old.actual c)
            actual (newᵒ {A} c) = NV.up A (New.actual c)
            actual (warrantᵒ p) = p
            actual carryᵒ p a = cross p (lower a)
            actual beforeᵒ = λ c → lift (Checked.before c)
            actual afterᵒ = λ c → lift (Checked.after c)
            actual (certificateᵒ c) = c

            module Eval = I.Model Value actual
            Closed = T.Term L.ε
            eval : ∀ {A} → Closed A → I.Val Value A
            eval t = Eval.eval t tt*

            embed-old-exact : ∀ {Γ A} (t : Old.T.Term Γ A) (ρ : Old.I.Env Old.Value Γ) →
              OV.up A (Old.Eval.eval t ρ) ≡ Eval.eval (OldCode.term t) (OV.env Γ ρ)
            embed-old-exact = OV.exact oldᵒ Old.actual actual (λ _ → refl)

            embed-new-exact : ∀ {Γ A} (t : New.T.Term Γ A) (ρ : New.I.Env New.Value Γ) →
              NV.up A (New.Eval.eval t ρ) ≡ Eval.eval (NewCode.term t) (NV.env Γ ρ)
            embed-new-exact = NV.exact newᵒ New.actual actual (λ _ → refl)

            -- The new receipt may also have arrived before its old origin
            -- was known. Its prefix witness suffices to open the old archive.
            recover : (b : New.Snapshot k n) →
              (Σ[ α ∈ Old.Receipt j n ] X.PrefixR n d α (New.Snapshot.prefix b)) →
              Closed (ground crossing)
            recover b origin = T.con (certificateᵒ (checked (fst prior) b (snd prior)))
              where prior = Q.recover b origin

            record-old : Old.Receipt j n → Closed OldArchive
            record-old α = OldCode.term (Old.T.app (Old.T.con (Old.saveᵒ j n)) (Old.T.con (Old.seenᵒ j n α)))

            record-new : New.Receipt k n → Closed NewArchive
            record-new β = NewCode.term (New.T.app (New.T.con (New.saveᵒ k n)) (New.T.con (New.seenᵒ k n β)))

            resume-old : ∀ {Ξ} → T.Term Ξ OldArchive → T.Term Ξ OldRunning
            resume-old t = T.app (T.con (oldᵒ (Old.resumeᵒ (Old.result j))))
              (T.app (T.con (oldᵒ (Old.packᵒ j n))) t)

            resume-new : ∀ {Ξ} → T.Term Ξ NewArchive → T.Term Ξ NewRunning
            resume-new t = T.app (T.con (newᵒ (New.resumeᵒ (New.result k))))
              (T.app (T.con (newᵒ (New.packᵒ k n))) t)

            installed : ∀ {Ξ} → T.Term Ξ (ground authority)
            installed = T.con (warrantᵒ (warrant offer))

            regraft-with : Closed (ground authority ⇒ OldArchive ⇒ NewArchive)
            regraft-with = T.lam (T.lam (T.app (T.con afterᵒ)
              (T.app (T.app (T.con carryᵒ) (T.var (L.pop L.top))) (T.var L.top))))

            regraft : Closed (OldArchive ⇒ NewArchive)
            regraft = T.app regraft-with installed

            -- The caller supplies its next computation as an ordinary
            -- function in the portal language. Its result can itself be a function.
            relay-with : ∀ {A} → Closed (ground authority ⇒ OldArchive ⇒ (NewRunning ⇒ A) ⇒ A)
            relay-with = T.lam (T.lam (T.lam (T.app (T.var L.top) (resume-new
              (T.app (T.con afterᵒ) (T.app (T.app (T.con carryᵒ) (T.var (L.pop (L.pop L.top))))
                (T.var (L.pop L.top))))))))

            relay : ∀ {A} → Closed (OldArchive ⇒ (NewRunning ⇒ A) ⇒ A)
            relay = T.app relay-with installed

            return-to-origin : ∀ {A} → Closed (ground crossing ⇒ (OldRunning ⇒ A) ⇒ A)
            return-to-origin = T.lam (T.lam (T.app (T.var L.top)
              (resume-old (T.app (T.con beforeᵒ) (T.var (L.pop L.top))))))

            regraft-computes : (a : Old.Snapshot j n) → lower (eval regraft (lift a)) ≡ Growth.grow a
            regraft-computes a = refl

            saved-computes : (α : Old.Receipt j n) →
              lower (eval (T.app regraft (record-old α))) ≡ Growth.grow (Old.take j n α)
            saved-computes α = refl

            carry-remembers : ∀ (a : Closed OldArchive) →
              eval (T.app (T.con beforeᵒ) (T.app (T.app (T.con carryᵒ) installed) a)) ≡ eval a
            carry-remembers a = refl

            recover-before : ∀ b (origin : Σ[ α ∈ Old.Receipt j n ] X.PrefixR n d α (New.Snapshot.prefix b)) →
              lower (eval (T.app (T.con beforeᵒ) (recover b origin))) ≡ Old.take j n (fst origin)
            recover-before b (α , h) = refl

            recover-after : ∀ b (origin : Σ[ α ∈ Old.Receipt j n ] X.PrefixR n d α (New.Snapshot.prefix b)) →
              lower (eval (T.app (T.con afterᵒ) (recover b origin))) ≡ b
            recover-after b (α , h) = refl

            -- This compares the actual calls into the two continuations,
            -- including the world, pending command and every related reply.
            -- Clients may choose different result types and observations.
            observe-with : ∀ {A D p} (w : Closed (ground authority))
              (left : Closed (OldRunning ⇒ A)) (right : Closed (NewRunning ⇒ D))
              (obs : I.Val Value A → I.Val Value D → Type p)
              (respect : ∀ a b → RunR a b → obs (eval left (lift (lift a))) (eval right (lift (lift b))))
              (term : Closed OldArchive) → obs (eval (T.app left (resume-old term)))
                (eval (T.app (T.app (T.app relay-with w) term) right))
            observe-with w left right obs respect term =
              respect _ _ (opened a (Step.grow a) (Step.grows a))
              where
              a = lower (eval term)
              module Step = Q.Forward (Warrant.answers (eval w)) using (grow; grows)

            observe : ∀ {A D p} (left : Closed (OldRunning ⇒ A)) (right : Closed (NewRunning ⇒ D))
              (obs : I.Val Value A → I.Val Value D → Type p)
              (respect : ∀ a b → RunR a b → obs (eval left (lift (lift a))) (eval right (lift (lift b))))
              (term : Closed OldArchive) →
              obs (eval (T.app left (resume-old term))) (eval (T.app (T.app relay term) right))
            observe = observe-with installed

            observe-return : ∀ {A D p} (left : Closed (OldRunning ⇒ A)) (right : Closed (NewRunning ⇒ D))
              (obs : I.Val Value A → I.Val Value D → Type p)
              (respect : ∀ a b → RunR a b → obs (eval left (lift (lift a))) (eval right (lift (lift b))))
              (term : Closed (ground crossing)) →
              obs (eval (T.app (T.app return-to-origin term) left))
                  (eval (T.app right (resume-new (T.app (T.con afterᵒ) term))))
            observe-return left right obs respect term =
              respect _ _ (opened (Checked.before c) (Checked.after c) (Checked.comparison c))
              where c = eval term
