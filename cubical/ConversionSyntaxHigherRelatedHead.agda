{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherRelatedHead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import ConversionSyntaxRelation
import ConversionSyntaxReplayPrefix as Prefix
import ResidentProtocol

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  open ConversionSyntaxRelation.Over Atom Edge using (module Src; module S; module O)
  -- A pending request is observable even in a model with no reply at
  -- its address. The head includes its warrant and reply-dependent route.
  module View {m} (G : O.Ground m) where
    module Source = Src.Run G using (Op; signature)
    module P = ResidentProtocol.Protocol Source.signature using (World; Program; ret; call; Play; end; value)

    Head : (P.World → Type m) → P.World → Type m
    Head A x = A x ⊎ Source.Op x

    head : ∀ {A x} → P.Program A x → Head A x
    head (P.ret v) = inl v
    head (P.call o _) = inr o

  module Between {m} (G G′ : O.Ground m) (rel : O.GroundRel G G′ m) where
    module C = ConversionSyntaxRelation.Over.For Atom Edge G G′ rel
      using (module D; module K; module L; module R; module Old; module T; Related; bridge)
    module L = View G
    module R = View G′
    module Cuts = Prefix.Between C.L.signature C.R.signature using (module LC; module RC; module Lifted)

    module At {Γ} (a : S.Ty (S.names Γ)) (γ : C.L.M.Env Γ) (δ : C.R.M.Env Γ)
              (e : C.K.envR Γ γ δ) where
      A : L.P.World → Type m
      A w = C.L.M.El a (γ , w)
      B : R.P.World → Type m
      B w = C.R.M.El a (δ , w)
      values : ∀ {u v} → C.D.WorldR u v → A u → B v → Type m
      values = C.Old.resultR a {γ} {δ} e
      module T = C.T a {γ} {δ} e using (ProgramR; retR; callR; PlayR; endR; valueR)
      module F = Cuts.Lifted C.bridge {A = A} {D = B} values using (PrefixR; cutR; residualR)

      HeadR : ∀ {u v} → C.D.WorldR u v → L.Head A u → R.Head B v → Type m
      HeadR d (inl l) (inl r) = values d l r
      HeadR d (inr o) (inr q) = C.Related d o q
      HeadR d (inl _) (inr _) = ⊥*
      HeadR d (inr _) (inl _) = ⊥*

      head-related : ∀ {u v s p q} → T.ProgramR {u} {v} s p q →
                     HeadR s (L.head p) (R.head q)
      head-related (T.retR d) = d
      head-related (T.callR d _) = d

      module Runs {u v s p q} (d : T.ProgramR {u} {v} s p q) where
        module After (n : ℕ) (α : Cuts.LC.Trace n p) (β : Cuts.RC.Trace n q)
                     (paired : F.PrefixR n d α β) where
          left = Cuts.LC.after n p α .snd
          right = Cuts.RC.after n q β .snd
          cut = F.cutR n d α β paired
          residual = F.residualR n d α β paired

          pending : HeadR cut (L.head left) (R.head right)
          pending = head-related residual

          -- Two particular suffix receipts determine the comparison at
          -- their final cuts, which indexes the proof relating their values.
          outcome : (ρ : L.P.Play left) (τ : R.P.Play right) → T.PlayR residual ρ τ →
            Σ[ z ∈ C.D.WorldR (L.P.end left ρ) (R.P.end right τ) ]
              values z (L.P.value left ρ) (R.P.value right τ)
          outcome ρ τ h = T.endR {d = residual} {ρ = ρ} {τ = τ} h ,
                          T.valueR {d = residual} {ρ = ρ} {τ = τ} h
