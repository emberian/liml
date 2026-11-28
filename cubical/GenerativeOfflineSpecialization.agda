{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeOfflineSpecialization where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty.Base
import PureLambdaSyntax as L
import GenerativeGroundMap as M
import GenerativeGroundMapPresentation as MT
import GenerativeGroundMapWords as Raw
import GenerativeGroundOwnership as O
import GenerativeGroundSelectors as Q
import GenerativeGroundStore as Store
import GenerativeNativeImage as Image
import GenerativeNativeSpecialization as Sem
import GenerativeRequestSource as R
import GenerativeRequestSubstitution as Move
import GenerativeTelescope as G
import GenerativeWireImage as Source
import GenerativeWirePacket as Packet
import GenerativeAnnotatedScope as Scope

-- The sender admitted the original image. Opening its clock prefix always
-- retains the word in order, even when several words act by the same path.
-- The old captured rows are supplied/examined by the separate map checker.
private
  clock : ℕ → List ℕ → Maybe (List Bool)
  clock zero _ = just []
  clock (suc n) (0 ∷ ws) = map-Maybe (false ∷_) (clock n ws)
  clock (suc n) (1 ∷ ws) = map-Maybe (true ∷_) (clock n ws)
  clock (suc _) _ = nothing

  clock-exact : (p : List Bool) (rest : List ℕ) → clock (length p) (map Image.bit p ++ rest) ≡ just p
  clock-exact [] rest = refl
  clock-exact (false ∷ p) rest = cong (map-Maybe (false ∷_)) (clock-exact p rest)
  clock-exact (true ∷ p) rest = cong (map-Maybe (true ∷_)) (clock-exact p rest)

  tail : ℕ → List Bool → List ℕ → List ℕ
  tail home p rows = home ∷ length p ∷ (map Image.bit p ++ rows)

  output : ℕ → List Bool → List ℕ → Maybe (List ℕ) → Maybe (List Bool) → Maybe (List ℕ)
  output home suffix rows (just slots) (just p) = just (slots ++ tail home (p ++ suffix) rows)
  output _ _ _ _ _ = nothing

-- The wire calculation assumes its ordinary image and target rows already
-- authenticated/formed. The public acceptance proof below checks *all*
-- entries of the intervening map prior to returning a rewritten image.
rebase : List ℕ → List Bool → List ℕ → List ℕ → Maybe (List ℕ)
rebase ns suffix rows (k ∷ p ∷ d ∷ c ∷ h ∷ n ∷ rest) =
  output h suffix rows (Raw.operands ns (k ∷ p ∷ d ∷ c ∷ [])) (clock n rest)
rebase _ _ _ _ = nothing

private
  remaps : ∀ {Γ Δ} (src : O.Layout Γ) {dst : O.Layout Δ} (f : M.Map src dst)
    (r : Q.Slots Γ) (old fresh : List ℕ) (home : ℕ) (p q : List Bool) →
    rebase (Raw.encode src f) q fresh (Q.words r ++ tail home p old) ≡
    just (Q.words (M.move-slots f r) ++ tail home (p ++ q) fresh)
  remaps src f r@(Q.slots k w d c) old fresh home p q =
    cong₂ (output home q fresh) (Raw.remaps src f r) (clock-exact p old)

-- Source and target may disagree on context length, ownership ordinals
-- and physical values. Only the map and the full current target cut
-- decide what each formerly free variable now denotes.
module SourceAt {Γ Δ} (g : Q.Ground Γ) (h : Q.Ground Δ)
  (T : G.Tel Γ) (U : G.Tel Δ) (V : G.Valid T) (W : G.Valid U) (r : R.Request T) where
  src = O.lower-layout g T
  dst = O.lower-layout h U
  private module Present = MT.Present g h T U using (certify; section)

  module Map (ns : List ℕ) (fit : Raw.Candidate src dst ns) where
    f = fst fit
    sub = MT.write g f
    paid = Present.certify V f
    target = Move.substitute {T = T} {U} sub paid r

    -- All four output operands agree with actually rebuilding the full
    -- typed source and normalizing it again in the target telescope.
    normalized : Q.lower h target ≡ M.move-slots f (Q.lower g r)
    normalized = M.Paid.selectors g h T U W sub paid r
      ∙ cong (λ m → M.move-slots m (Q.lower g r)) (Present.section V W f)

    module Install (donor : Store.D.Env Γ) (receiver : Store.D.Env Δ)
      (home : Bool) (route suffix : List Bool) where
      old-rows = Store.width src ∷ Store.rows src donor
      new-rows = Store.width dst ∷ Store.rows dst receiver
      archived = Image.packet g V r donor home route
      installed = Image.packet h W target receiver home (route ++ suffix)

      image : rebase ns suffix new-rows archived ≡ just installed
      image = cong (λ t → rebase t suffix new-rows archived) (sym (snd fit))
        ∙ remaps src f (Q.lower g r) old-rows new-rows (Image.bit home) route suffix
        ∙ cong (λ v → just (Q.words v ++ tail (Image.bit home) (route ++ suffix) new-rows)) (sym normalized)

      -- These source equalities are at the receiver's freshly loaded
      -- values. Every independent reply (including zero) is permitted.
      module Meaning = Sem.Capture h W sub paid r receiver
        using (read-at; key; warrant; continuation; module Run)

  -- A success contains the *same* witnesses accepted by the declarative
  -- telescope, whether the caller used a reordered/non-injective table or
  -- one that leaves some target tickets outside its image.
  specialize : (ns : List ℕ) → Store.D.Env Γ → Store.D.Env Δ →
    Bool → List Bool → List Bool → Maybe (List ℕ)
  specialize ns donor receiver home route suffix with Raw.check src dst ns
  ... | no _ = nothing
  ... | yes _ = rebase ns suffix (Store.width dst ∷ Store.rows dst receiver) (Image.packet g V r donor home route)

  specializes : (ns : List ℕ) (fit : Raw.Candidate src dst ns) (donor : Store.D.Env Γ)
      (receiver : Store.D.Env Δ) (home : Bool) (route suffix : List Bool) →
      specialize ns donor receiver home route suffix ≡ just (Map.Install.installed ns fit donor receiver home route suffix)
  specializes ns fit donor receiver home route suffix with Raw.check src dst ns
  ... | no bad = Cubical.Data.Empty.Base.rec (bad fit)
  ... | yes _ = Map.Install.image ns fit donor receiver home route suffix


-- Bind the result to the four authored terms and the precise source
-- declarations read by the raw image checker at the publishing cut.
module Authored {im Δ} (origin : Source.Origin im) (g : Q.Ground (Source.Image.spine im))
  (h : Q.Ground Δ) (U : G.Tel Δ) (W : G.Valid U) where
  private module Old = Source.Origin origin
  open SourceAt g h (Scope.scope Old.scope) U Old.valid W (Packet.At.Opening.request Old.opening) public
