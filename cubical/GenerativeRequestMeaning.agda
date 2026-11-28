{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestMeaning where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_; invEq; fiber)
open import Cubical.Foundations.Transport using (transport⁻-fillerExt)
import DependentInterface
import AuthoredNormalizationPath
import PureLambdaDenotation
import RequestConversion
import ResidentLanguage
import GenerativeEmbedding
import GenerativeRequestSource as Source
import GenerativeTelescope as G
import PureLambdaNormal as L

-- Tickets have a serializable arity value and key-specific evidence. The
-- actual resident can represent its reply type by any equivalent family.
module Model {ℓ} (K Ticket : Type ℓ) (Answers : K → Ticket → Type ℓ)
  (F : K → Type ℓ) (receipt : (k : K) → (Σ Ticket (Answers k)) ≃ F k) where
  private module Law = AuthoredNormalizationPath.Model K Ticket
  module E = GenerativeEmbedding.Model K Ticket Answers using (worlds; authored)
  module I = DependentInterface.Model K Ticket using (World; env)
  module D = PureLambdaDenotation.Model K Ticket using (Env; eval; extend; normalization)
  module R = RequestConversion.At K F (λ _ q → q) using (Payload)
  module P = ResidentLanguage.Machine.P K F (λ _ q → q) using (Program)

  module At {Γ} (T : G.Tel Γ) (x : K) (A : K → Type ℓ)
    (continue : (k : K) → F k → P.Program A k) where

    record Origin : Type ℓ where
      constructor seal
      field
        valid : G.Valid T
        source : Source.Request T
        world : I.World (E.worlds T)
    open Origin public

    module SourceAt (o : Origin) where
      private module S = Source.Request (source o)
      private module Normal = Source.Readback (valid o) (source o)
      normalized : Source.Request T
      normalized = Normal.emit

      γ : I.World (E.worlds T)
      γ = world o
      ρ : D.Env Γ
      ρ = I.env (E.worlds T) γ
      bound : G.Valid S.receiving
      bound = G.snocV (valid o) (G.replyF S.key-typed)

      key : K
      key = D.eval S.key ρ
      key-path : key ≡ D.eval (Source.Request.key normalized) ρ
      key-path = D.normalization S.key ρ

      abstract
        grant : Answers key (D.eval S.permit ρ)
        grant = fst (E.authored (valid o) S.permit-typed) γ

        grant-authored : grant ≡ fst (E.authored (valid o) S.permit-typed) γ
        grant-authored = refl

      loc : (u : Ticket) → Path K (D.eval S.destination (D.extend ρ u))
        (D.eval (Source.Request.destination normalized) (D.extend ρ u))
      loc u = D.normalization S.destination (D.extend ρ u)

      abstract
        key-derivation : key-path ≡ Law.route S.key ρ
        key-derivation = Law.agrees S.key ρ

        destination-derivation : (u : Ticket) → loc u ≡ Law.route S.destination (D.extend ρ u)
        destination-derivation u = Law.agrees S.destination (D.extend ρ u)

      result-token : (u : Ticket) → Path Ticket (D.eval S.callback (D.extend ρ u))
        (D.eval (Source.Request.callback normalized) (D.extend ρ u))
      result-token u = D.normalization S.callback (D.extend ρ u)

      abstract
        result-evidence : (u : Ticket) (w : Answers key u) → Answers (loc u i0) (result-token u i0)
        result-evidence u w = fst (E.authored bound S.callback-typed) (γ , u , w)

        result-authored : (u : Ticket) (w : Answers key u) →
          result-evidence u w ≡ fst (E.authored bound S.callback-typed) (γ , u , w)
        result-authored u w = refl

      -- Keep the original evidence, including its higher path data, as
      -- the four instruction operands are read back. The arriving token
      -- stays an actual bound variable throughout. Its warrant is taken
      -- back to the lexical reply family occupied by the old callback.
      grant-line : (i : Interval) → F (key-path i)
      grant-line i = fst (receipt (key-path i))
        (D.normalization S.permit ρ i ,
         transport-filler (λ j → Answers (key-path j) (D.normalization S.permit ρ j)) grant i)

      unpack : (i : Interval) → F (key-path i) → Σ Ticket (Answers (key-path i))
      unpack i = invEq (receipt (key-path i))

      stop : (i : Interval) → F (key-path i) → K
      stop i v = loc (fst (unpack i v)) i

      result : (i : Interval) (v : F (key-path i)) → F (stop i v)
      result i v = fst (receipt (stop i v)) (result-token u i , carried i)
        where
        u = fst (unpack i v)
        old = transport⁻-fillerExt (λ j → Answers (key-path j) u) i (snd (unpack i v))
        carried = transport-filler (λ j → Answers (loc u j) (result-token u j)) (result-evidence u old)

      dispatch : (i : Interval) → R.Payload x A (key-path i)
      dispatch i = grant-line i , stop i , (λ v → continue (stop i v) (result i v))
