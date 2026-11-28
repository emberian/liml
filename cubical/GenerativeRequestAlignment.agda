{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestAlignment where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeRequestSource as Src
import GenerativeRequestMeaning
import GenerativeAnnotationWarrants
import GenerativePaidComparison

-- The second callback is independently typed under its own incoming key.
record Edges {Γ} {T : G.Tel Γ} (f g : Src.Request T) : Type where
  constructor edits
  private module Left = Src.Request f
  private module Right = Src.Request g
  field
    key : Left.key L.≈ Right.key
    permit : Left.permit L.≈ Right.permit
    destination : Left.destination L.≈ Right.destination
    callback : Left.callback L.≈ Right.callback

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ)
    (F : Key → Type ℓ) (receipt : (k : Key) → (Σ Ticket (Answers k)) ≃ F k) where
  private module Base = GenerativePaidComparison.Model Key Ticket Answers using (Comparison; module W; module B; module D; module S)
  module C = Base using (Comparison)
  module M = GenerativeRequestMeaning.Model Key Ticket Answers F receipt using (module At; module I; module E; module P; module R)
  private module B = Base.B using (variables; formed)
  private module W = Base.W using (WEnv; evalW; read-vars; read-term; read-enter; extendW)
  private module D = Base.D using (sound; eval; extend)
  private module S = Base.S using (Slots; same-slots; bind-slots)
  private module Ann = GenerativeAnnotationWarrants.Model Key Ticket Answers using (same-variables)

  module Run (compare : C.Comparison) {Γ} (T : G.Tel Γ) (V X : G.Valid T)
      (f g : Src.Request T) (e : Edges f g) (γ : M.I.World (M.E.worlds T))
      (anchor : Key) (A : Key → Type ℓ) (continue : (k : Key) → F k → M.P.Program A k) where
    private
      module U = Src.Request f
      module Z = Src.Request g
      module E = Edges e
      module Live = M.At T anchor A continue using (seal; module SourceAt)
    module Left = Live.SourceAt (Live.seal V f γ) using (key; ρ; bound; grant; grant-authored; result-evidence; result-authored; key-path; dispatch)
    module Right = Live.SourceAt (Live.seal X g γ) using (key; ρ; bound; grant; grant-authored; result-evidence; result-authored; key-path; dispatch)
    private
      ρ = Left.ρ
      η = W.read-vars {s = T} (B.variables V) γ
      ξ = W.read-vars {s = T} (B.variables X) γ
      paid : S.Slots T T ρ η ξ
      paid = subst {A = W.WEnv T ρ} (λ w → S.Slots T T ρ η w)
        (Ann.same-variables V X γ) (S.same-slots T ρ η)

    key-path = D.sound E.key ρ
    permit-path = D.sound E.permit ρ
    address = λ (u : Ticket) → D.sound E.destination (D.extend ρ u)
    token = λ (u : Ticket) → D.sound E.callback (D.extend ρ u)

    grant : PathP (λ i → Answers (key-path i) (permit-path i)) Left.grant Right.grant
    grant = (Left.grant-authored ∙ W.read-term U.permit-typed (B.variables V) γ) ◁
      compare V X (G.eq-reply E.key) E.permit U.permit-typed Z.permit-typed ρ η ξ paid ▷
      sym (Right.grant-authored ∙ W.read-term Z.permit-typed (B.variables X) γ)

    private
      entry : (Y : G.Valid T) (r : Src.Request T) (u : Ticket)
        (z : Answers (D.eval (Src.Request.key r) ρ) u) →
        let module Q = Src.Request r
            module Origin = Live.SourceAt (Live.seal Y r γ) using (bound; result-evidence; result-authored)
        in Origin.result-evidence u z ≡ W.evalW Q.callback-typed (D.extend ρ u)
          (W.extendW {s = T} {A = G.reply Q.key} {ρ} {u} (W.read-vars {s = T} (B.variables Y) γ) z)
      entry Y r u z = Origin.result-authored u z ∙ W.read-term Q.callback-typed (B.variables Origin.bound) (γ , u , z)
        ∙ cong (W.evalW Q.callback-typed (D.extend ρ u))
          (W.read-enter {s = T} {A = G.reply Q.key} (B.variables Y)
            (B.formed (B.variables Y) (G.replyF Q.key-typed)) γ u z)
        where
        module Q = Src.Request r
        module Origin = Live.SourceAt (Live.seal Y r γ) using (bound; result-evidence; result-authored)

    callback : (u : Ticket) {z : Answers Left.key u} {w : Answers Right.key u}
      (p : PathP (λ i → Answers (key-path i) u) z w) →
      PathP (λ i → Answers (address u i) (token u i)) (Left.result-evidence u z) (Right.result-evidence u w)
    callback u {z} {w} p = entry V f u z ◁ compare Left.bound Right.bound (G.eq-reply E.destination)
      E.callback U.callback-typed Z.callback-typed (D.extend ρ u)
      (W.extendW {s = T} {A = G.reply U.key} {ρ} {u} η z)
      (W.extendW {s = T} {A = G.reply Z.key} {ρ} {u} ξ w)
      (S.bind-slots {s = T} {u = T} {ρ = ρ} {η = η} {ξ = ξ} paid (G.eq-reply E.key) u p)
      ▷ sym (entry X g u w)

    callback-line : (u : Ticket) → PathP (λ i → Answers (key-path i) u → Answers (address u i) (token u i))
      (Left.result-evidence u) (Right.result-evidence u)
    callback-line u = funExtNonDep {A = λ i → Answers (key-path i) u}
      {B = λ i → Answers (address u i) (token u i)} (callback u)

    -- The entire instruction moves together, including the resident
    -- program obtained by passing its real result to the continuation.
    dispatch : PathP (λ i → M.R.Payload anchor A (key-path i)) (Left.dispatch i0) (Right.dispatch i0)
    dispatch i = fst (receipt (key-path i)) (permit-path i , grant i) ,
      (λ v → address (fst (invEq (receipt (key-path i)) v)) i) ,
      (λ v → let u , w = invEq (receipt (key-path i)) v
                 k = address u i
             in continue k (fst (receipt k) (token u i , callback-line u i w)))
