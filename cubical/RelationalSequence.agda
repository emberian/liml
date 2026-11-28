{-# OPTIONS --cubical --safe --guardedness #-}
module RelationalSequence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentProtocol as RP
import RelationalPlay

-- At a call, reorganize the two concrete receipts and their comparison by
-- moving both first replies and their witness before the two residual runs.
private
  group-step : ∀ {l r a u z e}
    {L : Type l} {R : Type r} {A : L → Type a} {U : R → Type u}
    {T : L → R → Type z} (E : ∀ x y → T x y → A x → U y → Type e) →
    (Σ[ p ∈ Σ L A ] Σ[ q ∈ Σ R U ] Σ[ t ∈ T (fst p) (fst q) ] E (fst p) (fst q) t (snd p) (snd q)) ≃
    (Σ[ t ∈ (Σ[ x ∈ L ] Σ[ y ∈ R ] T x y) ]
       Σ[ l ∈ A (fst t) ] Σ[ r ∈ U (fst (snd t)) ] E (fst t) (fst (snd t)) (snd (snd t)) l r)
  group-step E = isoToEquiv (iso
    (λ { ((x , l) , (y , r) , t , e) → (x , y , t) , l , r , e })
    (λ { ((x , y , t) , l , r , e) → (x , l) , (y , r) , t , e })
    (λ _ → refl) (λ _ → refl))

-- A comparison is itself a resident interaction. Each cut keeps the two
-- worlds and the *chosen* comparison between them. A reply carries the
-- evidence that determines the successor cut.
module Between {w c r w′ c′ r′} (S : RP.Signature w c r) (T : RP.Signature w′ c′ r′) where
  module L = RP.Protocol S using (World; Command; Answer; next; Program; bind; Play; end; value)
  module R = RP.Protocol T using (World; Command; Answer; next; Program; bind; Play; end; value)
  module P = RelationalPlay.Between S T

  module Chain {b} (B : P.Bridge b) where
    open P.Bridge B

    paired : RP.Signature (ℓ-max w (ℓ-max w′ b)) (ℓ-max c (ℓ-max c′ b)) (ℓ-max r (ℓ-max r′ b))
    RP.Signature.World paired = Σ[ x ∈ L.World ] Σ[ y ∈ R.World ] WorldR x y
    RP.Signature.Command paired (x , y , s) = Σ[ c ∈ L.Command x ] Σ[ d ∈ R.Command y ] CommandR s c d
    RP.Signature.Answer paired (x , y , s) (c , d , o) =
      Σ[ v ∈ L.Answer x c ] Σ[ u ∈ R.Answer y d ] AnswerR o v u
    RP.Signature.next paired (x , y , s) (c , d , o) (v , u , t) =
      L.next x c v , R.next y d u , nextR t

    module J = RP.Protocol paired using (World; Program; ret; call; Play; end; value; bind; TwoPlays; sequence-equiv)

    module Packing {a a′ z} {A : L.World → Type a} {A′ : R.World → Type a′}
                   (VA : ∀ {x y} → WorldR x y → A x → A′ y → Type z) where
      module I = P.Lifted B VA using (ProgramR; retR; callR; PlayR; endR; valueR)

      Payload : J.World → Type (ℓ-max a (ℓ-max a′ z))
      Payload (x , y , s) = Σ[ v ∈ A x ] Σ[ u ∈ A′ y ] VA s v u

      pack : ∀ {x y} {s : WorldR x y} {p q} →
             I.ProgramR s p q → J.Program Payload (x , y , s)
      pack (I.retR {v = v} {u = u} t) = J.ret (v , u , t)
      pack (I.callR {c = c} {d = d} o k) =
        J.call (c , d , o) λ { (v , u , t) → pack (k v u t) }

      Runs : ∀ {x y} {s : WorldR x y} {p q} → I.ProgramR s p q → Type _
      Runs {p = p} {q} h = Σ[ l ∈ L.Play p ] Σ[ r ∈ R.Play q ] I.PlayR h l r

      receipt-equiv : ∀ {x y} {s : WorldR x y} {p q} (h : I.ProgramR s p q) →
                      Runs h ≃ J.Play (pack h)
      receipt-equiv (I.retR _) =
        isoToEquiv (iso (λ _ → tt*) (λ _ → tt* , tt* , tt*) (λ _ → refl) (λ _ → refl))
      receipt-equiv (I.callR o k) =
        group-step (λ v u t → I.PlayR (k v u t))
        ∙ₑ Σ-cong-equiv-snd (λ { (v , u , t) → receipt-equiv (k v u t) })

      bundle : ∀ {x y} {s : WorldR x y} {p q} (h : I.ProgramR s p q) → Runs h → J.Play (pack h)
      bundle h = fst (receipt-equiv h)

      -- Packing retains both endpoint values and the full comparison
      -- witness between them. That witness may be inspected at handoff.
      result : ∀ {x y} {s : WorldR x y} {p q} (h : I.ProgramR s p q) → Runs h → Σ J.World Payload
      result {p = p} {q} h (l , r , e) =
        (L.end p l , R.end q r , I.endR {d = h} {ρ = l} {τ = r} e) ,
        L.value p l , R.value q r , I.valueR {d = h} {ρ = l} {τ = r} e

      observed : ∀ {xy} (program : J.Program Payload xy) → J.Play program → Σ J.World Payload
      observed program run = J.end program run , J.value program run

      bundle-result : ∀ {x y} {s : WorldR x y} {p q} (h : I.ProgramR s p q) (a : Runs h) →
                        observed (pack h) (bundle h a) ≡ result h a
      bundle-result (I.retR _) _ = refl
      bundle-result (I.callR o k) = λ a →
        let left = fst a
            right = fst (snd a)
            evidence = snd (snd a)
        in bundle-result (k (fst left) (fst right) (fst evidence)) (snd left , snd right , snd evidence)

    module With {a a′ d d′ z z′}
      {A : L.World → Type a} {A′ : R.World → Type a′}
      {D : L.World → Type d} {D′ : R.World → Type d′}
      (VA : ∀ {x y} → WorldR x y → A x → A′ y → Type z)
      (VD : ∀ {x y} → WorldR x y → D x → D′ y → Type z′)
      (k : (x : L.World) → A x → L.Program D x)
      (j : (y : R.World) → A′ y → R.Program D′ y) where

      module Before = Packing VA using (Payload; pack)
      module After = Packing VD using (Payload; pack; Runs; receipt-equiv)
      module ARel = P.Lifted B VA using (ProgramR; retR; callR)
      module DRel = P.Lifted B VD using (ProgramR; retR; callR)

      module Sequence
        (thenR : ∀ {x y} {s : WorldR x y} {v u}
               → VA s v u → DRel.ProgramR s (k x v) (j y u)) where

        bindR : ∀ {x y} {s : WorldR x y} {p q}
          → ARel.ProgramR s p q → DRel.ProgramR s (L.bind p k) (R.bind q j)
        bindR (ARel.retR a) = thenR a
        bindR (ARel.callR o cont) = DRel.callR o (λ v u a → bindR (cont v u a))

        joint-resume : (xy : J.World) → Before.Payload xy → J.Program After.Payload xy
        joint-resume (x , y , s) (v , u , a) = After.pack (thenR a)

        pack-bind : ∀ {x y} {s : WorldR x y} {p q} (h : ARel.ProgramR s p q) →
          After.pack (bindR h) ≡ J.bind (Before.pack h) joint-resume
        pack-bind (ARel.retR _) = refl
        pack-bind (ARel.callR {c = c} {d = d} o cont) i =
          J.call (c , d , o) λ { (v , u , a) → pack-bind (cont v u a) i }

        -- Every concrete related pair of composite runs factors into a
        -- paired prefix and a continuation at its exact evidence-carrying cut.
        sequential-runs : ∀ {x y} {s : WorldR x y} {p q} (h : ARel.ProgramR s p q) →
          After.Runs (bindR h) ≃ J.TwoPlays joint-resume (Before.pack h)
        sequential-runs h =
          After.receipt-equiv (bindR h) ∙ₑ pathToEquiv (cong J.Play (pack-bind h))
          ∙ₑ J.sequence-equiv joint-resume (Before.pack h)
