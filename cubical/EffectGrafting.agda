{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGrafting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (tt*)
import EffectShape
import ResidentProtocol as RP

module For {w c r} (S : RP.Signature w c r) where
  open EffectShape.For S

  -- Substitute a possibly different future at each completed history.
  graft : ∀ {x} (s : Shape x) → ((ρ : Plays s) → Shape (End s ρ)) → Shape x
  graft leaf t = t tt*
  graft (node o k) t = node o (λ v → graft (k v) (λ ρ → t (v , ρ)))

  module Substitute {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) where
    History = Σ[ ρ ∈ Plays s ] Plays (t ρ)

  split : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) →
          Plays (graft s t) → Substitute.History s t
  split leaf t σ = tt* , σ
  split (node o k) t (v , σ) with split (k v) (λ ρ → t (v , ρ)) σ
  ... | ρ , u = (v , ρ) , u

  glue : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) →
         Substitute.History s t → Plays (graft s t)
  glue leaf t (tt* , u) = u
  glue (node o k) t ((v , ρ) , u) = v , glue (k v) (λ σ → t (v , σ)) (ρ , u)

  graft-runs : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) →
               Plays (graft s t) ≃ Substitute.History s t
  graft-runs s t = isoToEquiv (iso (split s t) (glue s t) (recover s t) (rejoin s t))
    where
    recover : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) (u : Substitute.History s t)
            → split s t (glue s t u) ≡ u
    recover leaf t (tt* , u) = refl
    recover (node o k) t ((v , ρ) , u) i = (v , p i .fst) , p i .snd
      where p = recover (k v) (λ σ → t (v , σ)) (ρ , u)

    rejoin : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ)) (σ : Plays (graft s t))
           → glue s t (split s t σ) ≡ σ
    rejoin leaf t σ = refl
    rejoin (node o k) t (v , σ) i = v , rejoin (k v) (λ ρ → t (v , ρ)) σ i

  where-ended : ∀ {x} (s : Shape x) (t : (ρ : Plays s) → Shape (End s ρ))
              (ρ : Plays s) (u : Plays (t ρ)) → End (graft s t) (glue s t (ρ , u)) ≡ End (t ρ) u
  where-ended leaf t tt* u = refl
  where-ended (node o k) t (v , ρ) u = where-ended (k v) (λ σ → t (v , σ)) ρ u

  -- Results travel with the *new* terminal cut; the attached chart can
  -- change worlds again after the old program has delivered its value.
  attach : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} {x}
           (s : Shape x) (f : Marks A s)
         → ((z : P.World) → A z → D B z) → D B x
  attach leaf f k = k _ (f tt*)
  attach {A = A} {B} (node o children) f k = family {A = B} o
    (λ v → attach {A = A} {B} (children v) (λ ρ → f (v , ρ)) k)

  graft-shape : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} {x}
                (s : Shape x) (f : Marks A s) (k : (z : P.World) → A z → D B z)
              → fst (attach {A = A} {B} s f k) ≡ graft s (λ ρ → k (End s ρ) (f ρ) .fst)
  graft-shape leaf f k = refl
  graft-shape {A = A} {B} (node o children) f k i = node o
    (λ v → graft-shape {A = A} {B} (children v) (λ ρ → f (v , ρ)) k i)

  quote-sequence : ∀ {a b} {A : P.World → Type a} {B : P.World → Type b} {x}
                 (p : P.Program A x) (k : (z : P.World) → A z → P.Program B z)
               → readback (P.bind p k) ≡ attach {A = A} {B} (fst (readback p)) (snd (readback p))
                                                   (λ z v → readback (k z v))
  quote-sequence (P.ret v) k = refl
  quote-sequence {B = B} (P.call o t) k i = family {A = B} o (λ v → quote-sequence (t v) k i)

  -- The semantic receipt in the readback is the original receipt, up to
  -- an equivalence which also computes the dependent value and final cut.
  forget-results : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) → P.Play p → Plays (fst (readback p))
  forget-results (P.ret _) _ = tt*
  forget-results (P.call o k) (v , ρ) = v , forget-results (k v) ρ

  live-runs : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) → P.Play p ≃ Plays (fst (readback p))
  live-runs p = isoToEquiv (iso (forget-results p) (play p) (recover p) (restore-play p))
    where
    play : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) → Plays (fst (readback p)) → P.Play p
    play (P.ret _) ρ = tt*
    play (P.call o k) (v , ρ) = v , play (k v) ρ

    recover : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) (σ : Plays (fst (readback p)))
            → forget-results p (play p σ) ≡ σ
    recover (P.ret _) tt* = refl
    recover (P.call o k) (v , ρ) i = v , recover (k v) ρ i

    restore-play : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) (ρ : P.Play p)
            → play p (forget-results p ρ) ≡ ρ
    restore-play (P.ret _) tt* = refl
    restore-play (P.call o k) (v , ρ) i = v , restore-play (k v) ρ i

  terminal : ∀ {a} {A : P.World → Type a} {x} (p : P.Program A x) (ρ : P.Play p)
           → Path (Σ P.World A) (End (readback p .fst) (forget-results p ρ) , readback p .snd (forget-results p ρ))
                                (P.end p ρ , P.value p ρ)
  terminal (P.ret _) _ = refl
  terminal (P.call o k) (v , ρ) = terminal (k v) ρ
