{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedWorlds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv; Σ-cong-equiv-snd; Σ-contractSnd)
open import Cubical.Data.Unit.Properties using (isContrUnit*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeEmbedding as Emb
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeReflectedEnvironment as Rep
import ReflectedRelationBase
import ReflectedRequestNaturality

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module F = Rep.For Atom Edge using (Fields; chart; module N; module R)
  private module E = Emb.Model K Ticket Answers using (module I; module D; worlds)
  private module Layout = Q.Model K Ticket using (key-read)
  private module O′ = ReflectedRelationBase.Over Atom Edge using (Ground)

  Receipt : K → Type m
  Receipt k = Σ Ticket (Answers k)
  read-model : O′.Ground m
  read-model = record { World = K ; Ticket = Receipt ; policy = policy ; point = point ; edge = edge }
  private module Natural = ReflectedRequestNaturality.For Atom Edge read-model using (module M; cast-value; ticket-value)
  module M = Natural.M using (Env; val-key; val; El; env)

  native : ∀ {Γ} → G.Tel Γ → Type m
  native T = E.I.World (E.worlds T)
  raw : ∀ {Γ} (T : G.Tel Γ) → native T → E.D.Env Γ
  raw T = E.I.env (E.worlds T)

  record Load {Γ : L.Ctx} (g : Q.Ground Γ) (T : G.Tel Γ) : Type m where
    private
      code = F.chart (O.lower-layout g T)
      module Rule = F.Fields (snd code) using (address)
    field
      equivalence : native T ≃ M.Env (fst code)
      names : (γ : native T) (v : L.Var Γ L.key) →
        M.val-key (Rule.address v) (fst equivalence γ) ≡ raw T γ v
  open Load

  -- The fresh issue may mention arbitrary key redexes in its prefix.
  -- Carry the original witness along their evaluation path. The ticket
  -- component stays available to both the resident and its continuation.
  module Next {Γ : L.Ctx} (g : Q.Ground Γ) (T : G.Tel Γ) (prefix : Load g T) (k : L.Term Γ L.key) where
    private
      code = F.chart (O.lower-layout g T)
      module Rule = F.Fields (snd code) using (address)
    name-path : (γ : native T) → E.D.eval k (raw T γ) ≡ M.val-key (Rule.address (Q.key-slot g k)) (fst (equivalence prefix) γ)
    name-path γ = Layout.key-read g k (raw T γ) ∙ sym (names prefix γ (Q.key-slot g k))

    repack : (γ : native T) → Receipt (E.D.eval k (raw T γ)) ≃
      Receipt (M.val-key (Rule.address (Q.key-slot g k)) (fst (equivalence prefix) γ))
    repack γ = Σ-cong-equiv-snd (λ x → pathToEquiv (cong (λ z → Answers z x) (name-path γ)))

  build : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) → Load g T
  build Q.emptyG G.root .equivalence = idEquiv _
  build Q.emptyG G.root .names γ ()
  build (Q.keyG g) (G.snoc T G.name) .equivalence =
    Σ-cong-equiv (equivalence (build g T)) (λ _ → Σ-contractSnd (λ _ → isContrUnit*))
  build (Q.keyG g) (G.snoc T G.name) .names γ L.vz = refl
  build (Q.keyG g) (G.snoc T G.name) .names γ (L.vs v) = names (build g T) (fst γ) v
  build (Q.ticketG g) (G.snoc T (G.reply k)) .equivalence =
    Σ-cong-equiv (equivalence (build g T)) (Next.repack g T (build g T) k)
  build (Q.ticketG g) (G.snoc T (G.reply k)) .names γ (L.vs v) = names (build g T) (fst γ) v

  module Handles {Γ : L.Ctx} (g : Q.Ground Γ) (T : G.Tel Γ) where
    private
      code = F.chart (O.lower-layout g T)
      module Rule = F.Fields (snd code) using (address; grant)
    live = equivalence (build g T)
    address = names (build g T)
    whole : (γ : native T) (v : L.Var Γ L.ticket) →
      Receipt (M.val-key (Rule.address (O.owner (O.lower-layout g T) v)) (fst live γ))
    whole γ v = M.val (Rule.grant v) (fst live γ)

  stored-raw : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) (γ : native T) (v : L.Var Γ L.ticket) →
    fst (Handles.whole g T γ v) ≡ raw T γ v
  stored-raw Q.emptyG G.root γ ()
  stored-raw (Q.keyG g) (G.snoc T G.name) γ (L.vs v) = cong fst
    (Natural.ticket-value _ F.R.drop-name _ (fst (Handles.live (Q.keyG g) (G.snoc T G.name)) γ)) ∙
    stored-raw g T (fst γ) v
  stored-raw (Q.ticketG g) (G.snoc T (G.reply k)) γ L.vz = cong fst
    (sym (Natural.cast-value (F.R.reply-pull _ F.R.drop) F.R.var
      (fst (Handles.live (Q.ticketG g) (G.snoc T (G.reply k))) γ)))
  stored-raw (Q.ticketG g) (G.snoc T (G.reply k)) γ (L.vs v) = cong fst
    (Natural.ticket-value _ F.R.drop _ (fst (Handles.live (Q.ticketG g) (G.snoc T (G.reply k))) γ)) ∙
    stored-raw g T (fst γ) v
