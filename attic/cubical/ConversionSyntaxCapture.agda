{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCapture where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ConversionSyntaxCompiler
import HandlerFrontier

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module Compiler = ConversionSyntaxCompiler.Over Atom Edge m
  open Compiler.F
  open R

  -- A source frame and one typed register per received ticket. Crossings
  -- never introduce a fictitious reply slot. The request address in a
  -- slot is itself source code over the earlier register layout.
  data Layout : Scope → Type universe where
    root : (Γ : S.Con) → Layout (Root Γ)
    received : ∀ {Ω Γ γ} → Layout Ω → (env : Env Ω Γ γ) → (q : S.Key Γ)
      → Layout (Extend Ω (replies (keyAt γ q)))

  module At (G : Gnd) where
    module E = Execute G
    module P = E.P
    module H = HandlerFrontier.Checkpoints E.Run.signature
    open E using (exec)
    open O.Ground G using (World)

    -- Contains first-order instructions and their current row. The two
    -- indices ensure a waiting caller accepts the restored result family.
    data Image : (World → Type m) → World → Type universe where
      save-image : ∀ {Ω z A} → Layout Ω → (body : Focused Ω z A) → (row : Ω G)
        → Image (A G row) (z G row)

    restore : ∀ {B z} → Image B z → P.Program B z
    restore (save-image _ body row) = exec body row

    Archives : ∀ {B z} → (n : ℕ) → P.Program B z → Type universe
    Archives {B} n p = (pre : H.Trace n p) →
      Σ[ image ∈ Image B (fst (H.after n p pre)) ] restore image ≡ snd (H.after n p pre)

    -- Construct the executable closure and its correctness at once. The
    -- two indices reduce on exactly the branch that supplied the prefix.
    archive : ∀ {Ω z A} (n : ℕ) (l : Layout Ω) (t : Focused Ω z A) (row : Ω G) →
      Archives n (exec t row)
    archive zero l t row s = save-image l t row , refl
    archive (suc n) l t@(finish reg) row s = save-image l t row , refl
    archive (suc n) l (test {γ = γ} e flag t f) row s with lower (O.Sem.val G flag (γ G row))
    ... | true = archive (suc n) l t row s
    ... | false = archive (suc n) l f row s
    archive (suc n) l (send tag e q w r t) row (v , s) = archive n (received l e q) t (row , v) s
    archive (suc n) l (travel e p t) row (_ , s) = archive n l t row s
    archive (suc n) l (yes e t f i) row s = archive (suc n) l t row s
    archive (suc n) l (no e t f i) row s = archive (suc n) l f row s

    capture : ∀ {Ω z A} (n : ℕ) (l : Layout Ω) (t : Focused Ω z A) (row : Ω G)
      (s : H.Trace n (exec t row)) → Image (A G row) (fst (H.after n (exec t row) s))
    capture n l t row s = fst (archive n l t row s)

    restore-capture : ∀ {Ω z A} (n : ℕ) (l : Layout Ω) (t : Focused Ω z A) (row : Ω G)
      (s : H.Trace n (exec t row)) → restore (capture n l t row s) ≡ snd (H.after n (exec t row) s)
    restore-capture n l t row s = snd (archive n l t row s)

    abstract
      source-archive : ∀ {Γ x a} (s : Src.Code Γ x a) (γ : O.Sem.Env G Γ) (n : ℕ) →
        Archives n (E.Run.run s γ)
      source-archive {Γ} s γ n =
        subst (Archives n) (Compiler.At.compile-exact G s γ) (archive n (root Γ) (compile s) γ)


    module Source {Γ x a} (s : Src.Code Γ x a) (γ : O.Sem.Env G Γ) (n : ℕ)
                  (prefix : H.Trace n (E.Run.run s γ)) where
      output : World → Type m
      output z = O.Sem.El G a (γ , z)
      saved : Image output (fst (H.after n (E.Run.run s γ) prefix))
      saved = fst (source-archive s γ n prefix)
      original-residual : restore saved ≡ snd (H.after n (E.Run.run s γ) prefix)
      original-residual = snd (source-archive s γ n prefix)
