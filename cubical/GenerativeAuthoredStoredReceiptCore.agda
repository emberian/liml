{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAuthoredStoredReceiptCore where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaStructure as S
import GenerativeTelescope as G
import GenerativeTelescopeActions as C
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeStoredReceipt
import PureLambdaDenotation
import GenerativeRelatedEnvironments
import GenerativeEmbedding
import GenerativeWarrants
import GenerativePaidComparison

module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ) where
  module Stored = GenerativeStoredReceipt.Model K Ticket Answers using (Total; stored)
  module E = GenerativeEmbedding.Model K Ticket Answers using (module I; worlds; El; convert-family; authored; formed; variables; Variables)
  private module W = GenerativeWarrants.Model K Ticket Answers using (WEnv; evalW; wkLine; read-vars; read-enter; read-term)
  private module D = PureLambdaDenotation.Model K Ticket using (Val; Env; extend; eval; sound; rename-eval)
  private module Slots = GenerativeRelatedEnvironments.Model K Ticket Answers using (same-slots)

  raw : ∀ {Γ} (T : G.Tel Γ) → E.I.World (E.worlds T) → D.Env Γ
  raw T = E.I.env (E.worlds T)

  private
    pack : ∀ {Γ} (A : G.Ty Γ L.ticket) (ρ : D.Env Γ) (x : Ticket) → E.El A ρ x → Stored.Total
    pack (G.reply k) ρ x w = D.eval k ρ , x , w

    -- The displayed comparison moves both indices along the written
    -- conversion. Packaging its three components retains that exact square.
    total-path : ∀ {Γ} {A B : G.Ty Γ L.ticket} (ρ : D.Env Γ) (e : A G.≅ B)
      {x y : Ticket} (p : x ≡ y) {w : E.El A ρ x} {z : E.El B ρ y} →
      PathP (λ i → E.convert-family e ρ (p i) i) w z → pack A ρ x w ≡ pack B ρ y z
    total-path ρ (G.eq-reply k) p h i = D.sound k ρ i , p i , h i

    -- WEnv weakens an older witness by transport along the inverse of the
    -- semantic weakening line. Run its filler backwards to read the row
    -- as it stood when its witness was deposited.
    unweaken : ∀ {Γ b} (A : G.Ty Γ L.ticket) (ρ : D.Env Γ) (x : D.Val b)
      (y : Ticket) (w : E.El A ρ y) → pack (G.wkTy A) (D.extend ρ x) y
      (transport (sym (W.wkLine A ρ x y)) w) ≡ pack A ρ y w
    unweaken (G.reply k) ρ x y w i =
      (D.rename-eval L.wk k (D.extend ρ x) ∙ refl) i , y ,
      transport-filler (sym (W.wkLine (G.reply k) ρ x y)) w (~ i)

    slot : ∀ {Γ} {T : G.Tel Γ} (V : G.Valid T) (γ : E.I.World (E.worlds T))
      (v : L.Var Γ L.ticket) → Stored.Total
    slot {T = T} V γ v = pack (G.lookup T v) (raw T γ) (raw T γ v) (W.read-vars (E.variables V) γ v)

    inherited : ∀ {Γ b} {T : G.Tel Γ} {A : G.Ty Γ b} (V : G.Valid T) (F : G.Form T A)
      (γ : E.I.World (E.worlds T)) (x : D.Val b) (w : E.El A (raw T γ) x) (v : L.Var Γ L.ticket) →
      slot (G.snocV V F) (γ , x , w) (L.vs v) ≡ slot V γ v
    inherited {T = T} {A} V F γ x w v =
      cong (pack (G.wkTy (G.lookup T v)) (D.extend (raw T γ) x) (raw T γ v))
        (λ i → W.read-enter {s = T} {A = A} ν (E.formed ν F) γ x w i (L.vs v))
      ∙ unweaken (G.lookup T v) (raw T γ) x (raw T γ v) (W.read-vars ν γ v)
      where ν = E.variables V

    slot-stored : ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T)
      (γ : E.I.World (E.worlds T)) (v : L.Var Γ L.ticket) → slot V γ v ≡ Stored.stored g T γ v
    slot-stored Q.emptyG G.rootV γ ()
    slot-stored (Q.keyG g) (G.snocV V G.nameF) (γ , x , w) (L.vs v) =
      inherited V G.nameF γ x w v ∙ slot-stored g V γ v
    slot-stored (Q.ticketG g) (G.snocV {T = T} V F@(G.replyF {k = k} _)) (γ , x , w) L.vz =
      cong (pack (G.wkTy (G.reply k)) (D.extend (raw T γ) x) x)
        (λ i → W.read-enter {s = T} {A = G.reply k} ν (E.formed ν F) γ x w i L.vz)
      ∙ unweaken (G.reply k) (raw T γ) x x w
      where ν = E.variables V
    slot-stored (Q.ticketG g) (G.snocV V F@(G.replyF _)) (γ , x , w) (L.vs v) =
      inherited V F γ x w v ∙ slot-stored g V γ v

    abstract
      to-slot : GenerativePaidComparison.Model.Comparison K Ticket Answers →
        ∀ {Γ} {T : G.Tel Γ} (V : G.Valid T) {k u} (d : G.Has T (G.reply k) u)
        (γ : E.I.World (E.worlds T)) (v : L.Var Γ L.ticket) →
        G.reply k G.≅ G.lookup T v → u L.≈ L.var v →
        (D.eval k (raw T γ) , D.eval u (raw T γ) , fst (E.authored V d) γ) ≡ slot V γ v
      to-slot agree {Γ} {T} V {k} {u} d γ v family term =
        cong (pack (G.reply k) ρ (D.eval u ρ)) (W.read-term d ν γ)
        ∙ total-path {A = G.reply k} {B = G.lookup T v} ρ family {x = D.eval u ρ} {y = ρ v}
            (D.sound term ρ) {w = W.evalW d ρ η} {z = η v}
            (agree {s = T} {u = T} {A = G.reply k} {B′ = G.lookup T v} {t = u} {v = L.var v}
              V V family term d (G.var v) ρ η η (Slots.same-slots T ρ η))
        where
        ρ : D.Env Γ
        ρ = raw T γ
        ν : E.Variables T
        ν = E.variables V
        η : W.WEnv T ρ
        η = W.read-vars {s = T} ν γ

      selected-family : ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) {k u}
        (d : G.Has T (G.reply k) u) → G.reply k G.≅ G.lookup T (Q.ticket-slot g u)
      selected-family g {T} V {k} {u} d = C.eq-trans
        (G.eq-reply (L.eq-trans (Q.key-eq g k) (S.eq-path (cong L.var (sym (O.licensed g V d))))))
        (C.eq-sym (O.lookup-owner g T (Q.ticket-slot g u)))

  -- The final endpoint is the original native triple at the selected
  -- declaration. Its evidence may distinguish values or have higher paths.
  abstract
    compare-stored : GenerativePaidComparison.Model.Comparison K Ticket Answers →
      ∀ {Γ} (g : Q.Ground Γ) {T : G.Tel Γ} (V : G.Valid T) {k u}
      (d : G.Has T (G.reply k) u) (γ : E.I.World (E.worlds T)) →
      (D.eval k (raw T γ) , D.eval u (raw T γ) , fst (E.authored V d) γ) ≡
      Stored.stored g T γ (Q.ticket-slot g u)
    compare-stored agree g V {u = u} d γ =
      to-slot agree V d γ (Q.ticket-slot g u) (selected-family g V d) (Q.ticket-eq g u)
      ∙ slot-stored g V γ (Q.ticket-slot g u)
