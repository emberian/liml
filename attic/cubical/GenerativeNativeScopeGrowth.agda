{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeScopeGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; [_]; length; map)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaStructure as St
import PureLambdaEquations as Eq
open import PureLambdaDiscrete using (varIndex)
import GenerativeTelescope as G
import GenerativeTelescopeActions as Fam
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSubstitution as Move
import GenerativeRequestSource as S
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeNativeCut as Cut
import GenerativeNativeImage as Image
import ConversionFrameFlight as Clock
open Store using (module D)

under : ℕ → ℕ
under zero = 0
under (suc n) = suc (suc n)

private
  lift-index : ∀ {Γ a} (v : L.Var (Γ L.▻ L.ticket) a) →
    varIndex (L.liftR (L.wk {A = L.ticket}) v) ≡ under (varIndex v)
  lift-index L.vz = refl
  lift-index (L.vs v) = refl

  keys : ∀ {Γ Δ} (g : Q.Ground Γ) (h : Q.Ground Δ) (r : L.Ren Γ Δ)
    (x : L.Term Γ L.key) (y : L.Term Δ L.key) → L.rename r x ≡ y →
    Q.key-slot h y ≡ r (Q.key-slot g x)
  keys g h r x y p = Q.key-unique _ _ (L.eq-trans (L.eq-sym (Q.key-eq h y))
    (L.eq-trans (St.eq-path (sym p)) (St.rename-eq r (Q.key-eq g x))))

  tickets : ∀ {Γ Δ} (g : Q.Ground Γ) (h : Q.Ground Δ) (r : L.Ren Γ Δ)
    (x : L.Term Γ L.ticket) (y : L.Term Δ L.ticket) → L.rename r x ≡ y →
    Q.ticket-slot h y ≡ r (Q.ticket-slot g x)
  tickets g h r x y p = cong (λ n → Q.ticket-slot h (L.embed n)) (Eq.nf-invariant
    (L.eq-trans (L.eq-sym (Q.ticket-eq h y))
    (L.eq-trans (St.eq-path (sym p)) (St.rename-eq r (Q.ticket-eq g x)))))

-- Keep the installed program and original world fixed, and grow its closing
-- environment by one independent paid reply. This is lexical weakening;
-- changing a closure to use the new slot is a different, valid substitution.
module Extend {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (g : Q.Ground Δ) (valid : G.Valid U)
  (σ : L.Sub Γ Δ) (fit : Z.SubFit T U σ) (req : S.Request T)
  (fresh-key : L.Term Δ L.key) (typed : G.Has U G.name fresh-key) where
  module Src = S.Request req
  V = G.snoc U (G.reply fresh-key)
  valid⁺ = G.snocV valid (G.replyF typed)
  g⁺ = Q.ticketG g

  σ⁺ : L.Sub Γ (Δ L.▻ L.ticket)
  σ⁺ v = L.rename L.wk (σ v)

  fit⁺ : Z.SubFit T V σ⁺
  fit⁺ v = Z.retag (Fam.ren-sub σ L.wk (G.lookup T v)) (Z.weaken (fit v))

  original = Move.substitute {T = T} {U} σ fit req
  extended = Move.substitute {T = T} {V} σ⁺ fit⁺ req
  module Old = Q.Slots (Q.lower g original)
  private
    module X = S.Request original
    module Y = S.Request extended

    under-ren : ∀ {a} (t : L.Term (Γ L.▻ L.ticket) a) →
      L.rename (L.liftR L.wk) (L.substT (L.liftS σ) t) ≡ L.substT (L.liftS σ⁺) t
    under-ren t = St.rename-subst (L.liftS σ) (L.liftR L.wk) t ∙ St.subst-cong (St.lift-ren-sub σ L.wk) t

  selectors : Q.lower g⁺ extended ≡ Q.slots (L.vs Old.key) (L.vs Old.permit)
    (L.liftR L.wk Old.destination) (L.liftR L.wk Old.callback)
  selectors i = Q.slots (keys g g⁺ L.wk X.key Y.key (St.rename-subst σ L.wk Src.key) i)
    (tickets g g⁺ L.wk X.permit Y.permit (St.rename-subst σ L.wk Src.permit) i)
    (keys (Q.ticketG g) (Q.ticketG g⁺) (L.liftR L.wk) X.destination Y.destination (under-ren Src.destination) i)
    (tickets (Q.ticketG g) (Q.ticketG g⁺) (L.liftR L.wk) X.callback Y.callback (under-ren Src.callback) i)

  header = suc (varIndex Old.key) ∷ suc (varIndex Old.permit) ∷ under (varIndex Old.destination) ∷
    under (varIndex Old.callback) ∷ []

  header-law : Q.words (Q.lower g⁺ extended) ≡ header
  header-law = cong Q.words selectors ∙ (λ i → suc (varIndex Old.key) ∷ suc (varIndex Old.permit) ∷
    lift-index Old.destination i ∷ lift-index Old.callback i ∷ [])

  private
    append-row : (rows : List Store.Row) (t r v : ℕ) →
      Store.flatten (rows ++ [ Store.row t r v ]) ≡ Store.flatten rows ++ (t ∷ r ∷ v ∷ [])
    append-row [] _ _ _ = refl
    append-row (Store.row a b c ∷ xs) t r v = cong (λ ys → a ∷ b ∷ c ∷ ys) (append-row xs t r v)

  shape = O.lower-layout g U
  owner = Q.key-slot g fresh-key

  -- The four selectors are exactly the HOL gf_under_reply shift. The
  -- sealed scope appends one (tag, owner-in-its-prefix, value) triple.
  image : (ρ : D.Env Δ) (v : ℕ) (home : Bool) (route : List Bool) →
    Image.packet g⁺ valid⁺ extended (D.extend ρ v) home route ≡ header ++
      (Image.bit home ∷ length route ∷ (map Image.bit route ++ (suc (Store.width shape) ∷
        (Store.rows shape ρ ++ (1 ∷ varIndex owner ∷ v ∷ [])))))
  image ρ v home route i = header-law i ++ (Image.bit home ∷ length route ∷
    (map Image.bit route ++ (suc (Store.width shape) ∷ append-row (Store.declarations shape ρ) 1 (varIndex owner) v i)))

  module Payment (E : Clock.Fact → Type) (home : Bool) where
    private module C = Cut.Cut E home using (src; Paid)
    -- In the proof-valued reading all old witnesses survive separately.
    -- The only new field is the grant for v at the selected fresh-key.
    extra : (ρ : D.Env Δ) (v : ℕ) →
      C.Paid (Store.store (O.lower-layout g⁺ V) (D.extend ρ v)) ≡
      (C.Paid (Store.store shape ρ) × E (C.src , D.eval fresh-key ρ , v))
    extra ρ v i = C.Paid (Store.store shape ρ) × E (C.src , Q.Model.key-read ℕ ℕ g fresh-key ρ (~ i) , v)
