{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayFrontierShift where

open import Cubical.Foundations.Prelude using (Type; Σ-syntax; _,_; fst; snd; lower; isContr; refl; _≡_; cong; _∙_; subst; subst-filler)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ConversionSyntaxReplayFrontier as Front
import ConversionSyntaxReplayFrontierResidual as Residual
import ConversionSyntaxReplayPrefix as PR
import HandlerFrontier as HF
import RelationalPlay
import ResidentProtocol as RP

private
  -- A successful origin is chosen up to contraction. Moving its evidence
  -- to another origin carries every dependent natural-valued measurement.
  select : ∀ {i j} {X : Type i} (x : X) (H : X → Type j)
           (position : (w : X) → H w → ℕ)
           (root : ((X → Empty.⊥) ⊎ (Σ[ c ∈ isContr X ] H (c .fst))) → ℕ)
           (success : (c : isContr X) (g : H (c .fst)) →
                       root (inr (c , g)) ≡ suc (position (c .fst) g))
           (f : (X → Empty.⊥) ⊎ (Σ[ c ∈ isContr X ] H (c .fst))) →
           Σ[ g ∈ H x ] root f ≡ suc (position x g)
  select x H position root success (inl missing) = Empty.rec (missing x)
  select x H position root success (inr (c , g)) =
    subst H path g , success c g ∙ cong suc (λ i → position (path i) (subst-filler H path g i))
    where
    path = c .snd x

module Between {w₀ c₀ r₀ w₁ c₁ r₁} (S : RP.Signature w₀ c₀ r₀) (T : RP.Signature w₁ c₁ r₁) where
  private
    module P = RelationalPlay.Between S T using (Bridge; module Bridge; module Lifted)
    module L = RP.Protocol S using (World; Answer; Program; next)
    module R = RP.Protocol T using (World; Answer; Program; next)
    module LC = HF.Checkpoints S using (Trace)
    module RC = HF.Checkpoints T using (Trace; after)

  module Lifted {e a b z} (B : P.Bridge e) {A : L.World → Type a} {D : R.World → Type b}
                (ValueR : ∀ {x y} → P.Bridge.WorldR B x y → A x → D y → Type z) where
    open P.Bridge B using (CommandR; AnswerR; nextR)
    open P.Lifted B {A = A} {D = D} ValueR using (ProgramR; retR; callR)
    open Front.Between.Lifted S T B {A = A} {D = D} ValueR using (First; offset; first-is-prop)
    private module Prefix = PR.Between.Lifted S T B {A = A} {D = D} ValueR using (PrefixR; residualR)
    open Residual.Join T D using (append)

    private
      cases : ∀ {ℓ} (Q : ∀ {x y s p q} → ProgramR {x} {y} s p q → Type ℓ) →
        (∀ {x y s v u} (r : ValueR {x} {y} s v u) → Q (retR r)) →
        (∀ {x y s c d} {l : (v : L.Answer x c) → L.Program A (L.next x c v)}
           {r : (u : R.Answer y d) → R.Program D (R.next y d u)} (o : CommandR s c d)
           (k : ∀ v u (t : AnswerR o v u) → ProgramR (nextR t) (l v) (r u)) → Q (callR o k)) →
        ∀ {x y s p q} (d : ProgramR {x} {y} s p q) → Q d
      cases Q at-ret at-call (retR r) = at-ret r
      cases Q at-ret at-call (callR o k) = at-call o k

    -- Offsets are counted from the original start. Crossing a matched prefix
    -- adds its length to the offset observed from its evidence-dependent cut.
    private
      Position : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) → Type _
      Position {p = p} {q = q} n m d =
          (α : LC.Trace n p) (β : RC.Trace n q) (h : Prefix.PrefixR n d α β)
            (tail : RC.Trace m (snd (RC.after n q β))) (f : First (n + m) d (append n m q β tail))
            (g : First m (Prefix.residualR n d α β h) tail) →
            offset (n + m) d (append n m q β tail) f ≡ n + offset m (Prefix.residualR n d α β h) tail g
    shift : ∀ {x y s p q} (n m : ℕ) (d : ProgramR {x} {y} s p q) → Position n m d
    shift zero m d α β h tail f g = cong (offset m d tail) (first-is-prop m d tail f g)
    shift (suc n) m d = cases (Position (suc n) m)
      (λ _ α β h tail f g → Empty.rec (lower f))
      (λ {l = left} {r = right} o k α β h tail f g →
      let v = α .fst
          u = β .fst
          t = h .fst
          full = append n m (right u) (β .snd) tail
          selected = select {X = Σ[ w ∈ _ ] AnswerR o w u} (v , t)
            (λ w → First (n + m) (k (w .fst) u (w .snd)) full)
            (λ w → offset (n + m) (k (w .fst) u (w .snd)) full)
            (offset (suc (n + m)) (callR {k = left} {h = right} o k) (u , full)) (λ _ _ → refl) f
      in selected .snd ∙ cong suc (shift n m (k v u t) (α .snd) (β .snd) (h .snd) tail (selected .fst) g)) d
