{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayScanIndex where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxReflected as C
import ConversionSyntaxRelation
import ReflectedParametricGrowth
import ConversionSyntaxReplayScan
import ConversionSyntaxReplayFrontier
import ConversionSyntaxReplayScanIndexCore as Fold

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module Src = C.Source Atom Edge using (module O; Code; module Run)

  module Growth {m} (Old : Src.O.Ground m) (Fresh : Src.O.Ground.World Old → Type m) where
    private
      module Base = ReflectedParametricGrowth.Install.Growth Atom Edge Old Fresh using
        (R; rel; module G; unique-old-source; fresh-has-no-predecessor)
      module Left = Src.Run Old using (module M; signature; Response)
      module Right = Src.Run Base.R using (module L; module M; run; signature; Response; advance; query; travel)
      module Rel = ConversionSyntaxRelation.Over.For Atom Edge Old Base.R Base.rel using
        (module Pair; module Old; module K; Related; at-port; at-path; bridge; replyR; fundamental)
    open Base.G using (World)
    module Read = ConversionSyntaxReplayScan.Source.Growth Atom Edge Old Fresh using
      (module RC; Event; event; Report; found; scan)
    private module Q = Right.L.P using (Program; ret; call)
    private module RC = Read.RC using (Trace)
    open Read using (Event; event; Report; found)

    -- Inspect a particular archive entry independently of the scanner.
    -- Looking past an earlier fresh reply is allowed. Only the reply at
    -- this exact position can supply its typed event.
    entry : ∀ {b y} {B : World → Type b} (i n : ℕ) (q : Q.Program B y) → RC.Trace n q → Maybe Event
    entry i zero q β = nothing
    entry i (suc n) (Q.ret _) β = nothing
    entry (suc i) (suc n) (Q.call o k) (u , β) = entry i n (k u) β
    entry zero (suc n) (Q.call (Right.travel _ _) _) β = nothing
    entry zero (suc n) (Q.call (Right.query _ _) _) (inl _ , _) = nothing
    entry {y = y} zero (suc n) (Q.call (Right.query tag (addr , w , route)) _) (inr v , _) =
      just (event tag y addr w route v)

    Located : ℕ → ℕ → Maybe Event → Report → Type m
    Located j i at-index report = Σ[ e ∈ Event ] ((report ≡ found (i + j) e) × (at-index ≡ just e))

    private
      bump : ∀ {j i a r} → Located (suc j) i a r → Located j (suc i) a r
      bump {j} {i} (e , seen , actual) = e , seen ∙ cong (λ n → found n e) (+-suc i j) , actual

      -- The indexed tree recursion only needs these two local laws. A
      -- missing reply can occur only on a query; a matched reply advances
      -- both the archive position and the scanner's absolute cursor.
      missing-here : ∀ {b x y s c d} {B : World → Type b}
        (h : Rel.Related {x} {y} s c d) (j n : ℕ)
        (k : (u : Right.Response y d) → Q.Program B (Right.advance y d u))
        (u : Right.Response y d) (β : RC.Trace n (k u)) →
        ((Σ[ v ∈ Left.Response x c ] Rel.replyR h v u) → ⊥) →
        Located j zero (entry zero (suc n) (Q.call d k) (u , β))
                       (Read.scan j (suc n) (Q.call d k) (u , β))
      missing-here (Rel.at-path _ _) j n k u β missing = Empty.rec (missing (tt* , tt*))
      missing-here (Rel.at-port _ h) j n k (inl v) β missing =
        Empty.rec (missing (Base.unique-old-source (fst h) v .fst))
      missing-here {y = y} (Rel.at-port {u = addr , w , route} tag h) j n k (inr v) β _ =
        event tag y addr w route v , refl , refl

      past-match : ∀ {b x y s c d} {B : World → Type b}
        (h : Rel.Related {x} {y} s c d) (j n i : ℕ)
        (k : (u : Right.Response y d) → Q.Program B (Right.advance y d u))
        (v : Left.Response x c) (u : Right.Response y d) (β : RC.Trace n (k u)) →
        Rel.replyR h v u → Located (suc j) i (entry i n (k u) β) (Read.scan (suc j) n (k u) β) →
        Located j (suc i) (entry (suc i) (suc n) (Q.call d k) (u , β))
                          (Read.scan j (suc n) (Q.call d k) (u , β))
      past-match (Rel.at-path _ _) j n i k v u β t = bump {j = j} {i = i}
      past-match (Rel.at-port _ _) j n i k v (inl u) β t = bump {j = j} {i = i}
      past-match (Rel.at-port _ h) j n i k v (inr u) β t = λ _ →
        Empty.rec (Base.fresh-has-no-predecessor (fst h) v u t)

    module Against {a b z} {A : World → Type a} {B : World → Type b}
                   (ValueR : ∀ {x y} → x ≡ y → A x → B y → Type z) where
      private module T = Rel.Pair.Lifted Rel.bridge {A = A} {D = B} ValueR using (ProgramR; retR; callR)
      module F = ConversionSyntaxReplayFrontier.Between.Lifted Left.signature Right.signature Rel.bridge
        {A = A} {D = B} ValueR using (First; offset)

      private
        At : ∀ {y} (i n : ℕ) (q : Q.Program B y) → RC.Trace n q → Type m
        At i n q β = (j : ℕ) → Located j i (entry i n q β) (Read.scan j n q β)

        module Search = Fold.Between.Along.With Left.signature Right.signature Rel.bridge
          {A = A} {D = B} ValueR At
          (λ h n k u β missing j → missing-here h j n k u β missing)
          (λ h n i k v u β t next j → past-match h j n i k v u β t (next (suc j)))
          using (find)

      -- A certificate of first failure selects exactly the entry reported
      -- by a receiver that has only the grown archive and its starting offset.
      locate : ∀ {x y s p q} (j n : ℕ) (d : T.ProgramR {x} {y} s p q) (β : RC.Trace n q)
               (f : F.First n d β) →
               Located j (F.offset n d β f) (entry (F.offset n d β f) n q β) (Read.scan j n q β)
      locate j n d β f = Search.find n d β f j

    module Runs {Γ x a} (c : Src.Code Γ x a) {γ δ} (e : Rel.K.envR Γ γ δ) where
      private
        grown = Right.run c δ
        comparison = Rel.fundamental c {γ} {δ} e
      module Check = Against {A = λ w → Left.M.El a (γ , w)} {B = λ w → Right.M.El a (δ , w)}
                             (Rel.Old.resultR a {γ} {δ} e) using (module F; locate)

      scan-index : (j n : ℕ) (β : RC.Trace n grown) (f : Check.F.First n comparison β) →
        let i = Check.F.offset n comparison β f in
        Located j i (entry i n grown β) (Read.scan j n grown β)
      scan-index j n β f = Check.locate j n comparison β f
