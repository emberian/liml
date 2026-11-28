{-# OPTIONS --cubical --safe --guardedness #-}
module CertifiedChartProgramRequest where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (_≟_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Int.Properties using (discreteℤ)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt*)
import Cubical.Data.Empty.Base as Empty
open import OpenImageWire as W using (Words)
import ClockProofWire as Z
import ClockProofWireMachine as Bits
import ChartProofTransformer as E
import ChartProofWire as Code
import ResidentChartProofEditor as Vat
import CertifiedClockProgramRequest as M
import ReflectedClockCoalescence as C
import RequestClockSheetGrowth as G
import RequestClockSheets as R
import ReflectedRequestClockSheetSource as S
import ReflectedRequestClockSheets as Sheet

Operand = E.Program × ℤ

private
  operand = W.pair Code.framed Z.signed
  module One = W.Closed operand
  module Two = W.Closed (W.pair operand operand)

data Request : Type where
  single : Operand → Request
  compare : Operand × Operand → Request

encode : Request → Words
encode (single a) = 2 ∷ One.save a
encode (compare ab) = 3 ∷ Two.save ab

decode : Words → Maybe Request
decode (2 ∷ w) = map-Maybe single (One.load w)
decode (3 ∷ w) = map-Maybe compare (Two.load w)
decode _ = nothing

roundtrip : (p : Request) → decode (encode p) ≡ just p
roundtrip (single a) = cong (map-Maybe single) (One.load-save a)
roundtrip (compare ab) = cong (map-Maybe compare) (Two.load-save ab)

private
  canonical-map : ∀ {A B : Type} (f : A → B) (m : Maybe A) {p} →
    map-Maybe f m ≡ just p → Σ[ a ∈ A ] ((m ≡ just a) × (f a ≡ p))
  canonical-map f nothing bad = Empty.rec (¬nothing≡just bad)
  canonical-map f (just a) h = a , refl , just-inj _ _ h

canonical : ∀ w {p} → decode w ≡ just p → encode p ≡ w
canonical [] h = Empty.rec (¬nothing≡just h)
canonical (0 ∷ _) h = Empty.rec (¬nothing≡just h)
canonical (1 ∷ _) h = Empty.rec (¬nothing≡just h)
canonical (2 ∷ w) h with canonical-map single (One.load w) h
... | a , src , found = sym (cong encode found) ∙ cong (2 ∷_) (One.save-load w src)
canonical (3 ∷ w) h with canonical-map compare (Two.load w) h
... | ab , src , found = sym (cong encode found) ∙ cong (3 ∷_) (Two.save-load w src)
canonical (suc (suc (suc (suc _))) ∷ _) h = Empty.rec (¬nothing≡just h)

private
  result : Operand → ℤ
  result (f , n) = E.eval f n

pair-result : ℤ → ℤ → Words
pair-result a b = 4 ∷ Z.zig a ∷ Z.zig b ∷ Bits.whole-bit a b ∷ Bits.projected-bit a b ∷ []

respond : Request → Words
respond (single a) = 3 ∷ Z.zig (result a) ∷ []
respond (compare (a , b)) = pair-result (result a) (result b)

private
  reply : Maybe Request → Words
  reply nothing = 0 ∷ []
  reply (just r) = respond r

-- This is the chart branch of the combined native dispatcher (opcodes 2 and 3).
machine : Words → Words
machine w = reply (decode w)

accepts : ∀ p → machine (encode p) ≡ respond p
accepts p = cong reply (roundtrip p)

received : ∀ w {p} → decode w ≡ just p → (encode p ≡ w) × (machine w ≡ respond p)
received w h = canonical w h , cong reply h

from-play : E.Program → M.Receipt → Operand
from-play f r = f , M.Receipt.winding r

run : E.Program → M.Receipt → Words
run f r = encode (single (from-play f r))

merge : E.Program → M.Receipt → E.Program → M.Receipt → Words
merge f r g s = encode (compare (from-play f r , from-play g s))

run-sound : ∀ {Δ} (δ : S.M.Env Δ) (f : E.Program) (r : M.Receipt) → machine (run f r) ≡
  3 ∷ Z.zig (R.read-delivery (Sheet.install (S.M.val (Vat.resume {Δ} f r) δ))) ∷ []
run-sound {Δ} δ f r = accepts (single (from-play f r)) ∙
  cong (λ n → 3 ∷ Z.zig n ∷ []) (sym (Vat.callback {Δ} δ f r))

module Gate (f g : E.Program) (r s : M.Receipt) where
  module H = Vat.Merge f g r s
  open H using (left; right; a; b)

  answers : machine (merge f r g s) ≡ pair-result left right
  answers = accepts (compare (from-play f r , from-play g s))

  full : Bits.whole-bit left right ≡ 1 → C.Merge.Regrafts a b
  full h = H.full (Bits.satisfied (discreteℤ left right) h)

  full-required : C.Merge.Regrafts a b → Bits.whole-bit left right ≡ 1
  full-required h = Bits.confirms (discreteℤ left right) (H.requires h)

  project : Bits.projected-bit left right ≡ 1 → C.projected a ≡ C.projected b
  project h = H.project (Bits.satisfied (G.odd left ≟ G.odd right) h)

  project-required : C.projected a ≡ C.projected b → Bits.projected-bit left right ≡ 1
  project-required h = Bits.confirms (G.odd left ≟ G.odd right) (H.project-requires h)

reversed-request same-peer-request : Words
reversed-request = run Vat.distinguish (M.named (negsuc 0))
same-peer-request = merge Vat.distinguish (M.named (pos 1)) (E.set (pos 1)) (M.named (pos 1))

reversed-response : machine reversed-request ≡ 3 ∷ 13 ∷ []
reversed-response = refl

same-peer-response : machine same-peer-request ≡ 4 ∷ 14 ∷ 2 ∷ 0 ∷ 1 ∷ []
same-peer-response = refl
