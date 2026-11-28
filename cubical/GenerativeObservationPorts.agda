{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationPorts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
import GenerativeObservationDispatch
import ResidentLanguage

-- Method invocations are first-class request ports. A method port stores
-- its cut, address, and entire paid subject, including its warrant.
module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = GenerativeObservationDispatch.Model Addr K T Answers using (Installation; module Installation; module Installed; Paid; request; read)
  data Port : Type ℓ where
    place : K → Port
    method : K → Addr → M.Paid → Port

  subject : Port → K
  subject (place k) = k
  subject (method c a p) = fst p

  gate : Port → Port → Port
  gate _ q = place (subject q)

  module Installed (table : M.Installation) where
    F : Port → Type ℓ
    F (place k) = Σ T (Answers k)
    F (method c a (k , u , h)) = M.Installation.CanRead table c a k u h

    module P = M.Installed.P table using (Program; Play; ret; call; value; end)
    module R = ResidentLanguage.Machine.P Port F gate using (Program; Play; ret; call; value; end)
    From = P.Program (λ _ → M.Paid)
    To = R.Program (λ _ → M.Paid)

    compile : ∀ {c} → From c → To (place c)
    compile (P.ret v) = R.ret v
    compile (P.call (M.request (k , u , h)) f) =
      R.call (place k , (u , h) , (λ _ → place k)) (λ v → compile (f v))
    compile {c} (P.call (M.read a p@(k , u , h)) f) =
      R.call (method c a p , (u , h) , (λ _ → place c)) (λ v → compile (f v))

    -- Reading earns the installed capability as its answer; the older
    -- subject warrant is the permit for issuing that read. Neither is erased.
    plays : ∀ {c} (p : From c) → P.Play p ≃ R.Play (compile p)
    plays (P.ret _) = idEquiv _
    plays (P.call (M.request _) f) = Σ-cong-equiv-snd (λ v → plays (f v))
    plays (P.call (M.read _ _) f) = Σ-cong-equiv-snd (λ v → plays (f v))

    result : ∀ {c} (p : From c) (r : P.Play p) →
      Path (Σ Port (λ _ → M.Paid))
        (place (P.end p r) , P.value p r)
        (R.end (compile p) (fst (plays p) r) , R.value (compile p) (fst (plays p) r))
    result (P.ret _) r = refl
    result (P.call (M.request _) f) (v , r) = result (f v) r
    result (P.call (M.read _ _) f) (v , r) = result (f v) r
