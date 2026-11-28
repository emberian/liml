{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchWordRelay where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Nat.Base using (ℕ)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeSequenceEncoding as E
import GenerativeBranchArchive as W
import GenerativeBranchArchiveMap as Map
import GenerativeBranchArchiveComposition as Fusion
import GenerativeBranchWords
import GenerativeBranchWordsExecution
import GenerativeBranchArchiveRelay
import GenerativeBranchRegraft
import GenerativeBranchRun

-- A vat can receive and forward a normal wire without access to its
-- author's source. The map rewrites dormant blocks alongside active ones.
module Protocol {Addr : Type} (methods : E.Names Addr) where
  module Wire = GenerativeBranchWords.Protocol methods using (Accepted; send; unique)

  forward : ∀ {Γ Δ} {s : G.Tel Γ} {ws} → L.Sub Γ Δ → Wire.Accepted s ws → List ℕ
  forward σ (b , _ , _) = Wire.send (Map.map σ b)

  pay : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} {ws} (V : G.Valid u)
    (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (old : Wire.Accepted s ws) → Wire.Accepted u (forward σ old)
  pay V σ fit (b , _ , h) = Map.map σ b , refl , Map.Checked.pay σ fit b h V

  -- Even a new parsing and a different receipt in the intermediate vat
  -- give exactly the same numeric output under a composed transmission.
  compose : ∀ {Γ Δ Θ} {s : G.Tel Γ} {u : G.Tel Δ} {ws} (σ : L.Sub Γ Δ) (τ : L.Sub Δ Θ)
    (old : Wire.Accepted s ws) (at-middle : Wire.Accepted u (forward σ old)) →
    forward τ at-middle ≡ forward (λ v → L.substT τ (σ v)) old
  compose σ τ (b , _ , _) (mid , p , _) = cong Wire.send
    (cong (Map.map τ) (Wire.unique p) ∙ Fusion.compose σ τ b)

  module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
    private
      module S = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; module Installed)
      module Source = GenerativeBranchRegraft.Model Addr K T Answers using (Tracks)

    module Installed (table : S.M.Installation) where
      private
        module R = S.Installed table using (Resident; run)
        module Vat = GenerativeBranchWordsExecution.Protocol.Model.Installed methods K T Answers table using (receive)
        module Relay = GenerativeBranchArchiveRelay.Model.Installed Addr K T Answers table using (receive)

      execute : ∀ {Γ Δ} {s : G.Tel Γ} {u : G.Tel Δ} {ws} (V : G.Valid u)
        (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ) (old : Wire.Accepted s ws) (new : Wire.Accepted u (forward σ old))
        (receiver : S.Environment u) (captured : S.Environment s) →
        Source.Tracks s u σ fit receiver captured → {c d : K} (clock : c ≡ d) →
        PathP (λ i → R.Resident (clock i)) (Vat.receive new receiver c) (Vat.receive old captured d)
      execute {s = s} {u} V σ fit (b , _ , h) (next , code , k) receiver captured tracks {c} clock =
        (λ i → R.run (W.reopen u (path i) (payment i)) receiver c) ◁
          Relay.receive V σ fit b h (payment i1) receiver captured tracks clock
        where
        path : next ≡ Map.map σ b
        path = Wire.unique code
        payment = transport-filler (cong (W.Receipt u) path) k
