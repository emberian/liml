{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxHigher as Higher
import ConversionSyntaxHigherAdequacy as Adequacy
import ReflectedRelationBase as Basis
import ConversionSyntaxOperandsCapture

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module H where
    module S = Higher.Over.S Atom Edge using (Con; Key; Ty; names)
    module T = Higher.Over.T Atom Edge using (Term)
    module L = Higher.Over.L Atom Edge using (ε)
    open Higher.Over Atom Edge public using (Pg)
  module P where
    module O = Basis.Over Atom Edge using (Ground)
  module L = H.L
  module T = H.T

  module At {m} (G : P.O.Ground m) where
    module S where
      module Source = Adequacy.Over.At.Source Atom Edge G using (signature)
      module Tree = Adequacy.Over.At.Tree Atom Edge G using (World; Answer; Program; ret; call; Play; end; value)
      module Direct = Adequacy.Over.At.Direct Atom Edge G using (eval)
      module E = Adequacy.Over.At.E Atom Edge G using (compile-exact)
      open Adequacy.Over.At Atom Edge G public using (adequate)
    module M = Basis.Over.Sem Atom Edge G using (Env; El; val-key)
    module Layouts = ConversionSyntaxOperandsCapture.Over.Cap Atom Edge m using (root)
    module V where
      module C where
        module E = ConversionSyntaxOperandsCapture.Over.At.C.E Atom Edge m G using (exec)
        open ConversionSyntaxOperandsCapture.Over.At.C Atom Edge m G public using (Archives; archive; Image)
      module Cuts = ConversionSyntaxOperandsCapture.Over.At.H Atom Edge m G using (Trace; after)
      open ConversionSyntaxOperandsCapture.Over.At Atom Edge m G public using (resume; resume-exact)

    module Receiving {Γ : H.S.Con} {x : H.S.Key Γ} {a : H.S.Ty (H.S.names Γ)} (γ : M.Env Γ) where
      Text : Type ℓ
      Text = T.Term L.ε (H.Pg Γ x a)
      result : S.Tree.World → Type m
      result z = M.El a (γ , z)
      run : Text → S.Tree.Program result (M.val-key x γ)
      run t = S.Direct.eval t tt* γ

      abstract
        archives : (t : Text) (n : ℕ) → V.C.Archives n (run t)
        archives t n = subst (V.C.Archives n) to-source
          (V.C.archive n (Layouts.root Γ) E.instructions γ)
          where
          module E = Adequacy.Over.At.Closed Atom Edge G t γ using (instructions; plan)
          to-source : V.C.E.exec E.instructions γ ≡ run t
          to-source = EVAL.compile-exact E.plan γ ∙ S.adequate t tt* tt* tt* γ
            where module EVAL = S.E

      module Save (t : Text) (n : ℕ) (prefix : V.Cuts.Trace n (run t)) where
        cut : S.Tree.World
        cut = fst (V.Cuts.after n (run t) prefix)
        pending : S.Tree.Program result cut
        pending = snd (V.Cuts.after n (run t) prefix)
        image : V.C.Image result cut
        image = fst (archives t n prefix)
        reload : V.resume image ≡ pending
        reload = V.resume-exact image ∙ snd (archives t n prefix)

      -- Vary a piece of authored code through an actual higher path and
      -- carry its particular prefix. The result moves the machine image
      -- and its reload certificate over the same observed cut.
      module Carry {t u : Text} (p : t ≡ u) (n : ℕ) {α : V.Cuts.Trace n (run t)} {β : V.Cuts.Trace n (run u)}
                   (q : PathP (λ i → V.Cuts.Trace n (run (p i))) α β) where
        reached : Save.cut t n α ≡ Save.cut u n β
        reached i = Save.cut (p i) n (q i)
        archived : PathP (λ i → V.C.Image result (reached i)) (Save.image t n α) (Save.image u n β)
        archived i = Save.image (p i) n (q i)
        continuation : PathP (λ i → S.Tree.Program result (reached i)) (Save.pending t n α) (Save.pending u n β)
        continuation i = Save.pending (p i) n (q i)
        reload-square : PathP (λ i → V.resume (archived i) ≡ continuation i)
          (Save.reload t n α) (Save.reload u n β)
        reload-square i = Save.reload (p i) n (q i)
