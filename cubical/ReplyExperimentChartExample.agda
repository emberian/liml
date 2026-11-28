{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartExample where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Agda.Builtin.Nat using (_==_)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_; _or_)
open import Cubical.Data.Bool.Properties using (false≢true; isSetBool)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-asym; ¬m<m; ≤-refl)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ≡Prop)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
import Cubical.Data.Fin.Recursive.Base as Fin
import ReplyUniverse as U
import ReplyUniverseTyping as Formation
import ReplyUniverseProjection as RP
import ReplyExperimentChartSyntax as S
import ReplyExperimentChartCover as C
import ReplyExperimentChartPushout as Push
import ReplyExperimentChartPlays as Plays

-- The receiver reads a local natural a, then asks for a witness in
-- ground 13 (a + 3). Two new facts admit a diagonal and a lower triangle.
facts = U.fact 13 50 47 ∷ U.fact 13 63 1 ∷ RP.Swap.fs
Facts = RP.Allowed facts
env : Formation.Cut.Env Facts RP.Γ (U.registers RP.Swap.row)
env = (((((tt* , tt*) , tt*) , tt*) , refl) , refl) , tt*
module E = Plays.At Facts RP.formation RP.Swap.row env []

FutureAt : C.Point → Type
FutureAt x = E.Future (Plays.words (C.encode x))

run : (a b : ℕ) → Facts 13 (a + 3) b → E.Play
run a b h = tt* , (a , tt*) , (tt* , tt* , tt*) , (b , h) , (tt* , tt* , tt*) , tt* , tt*

future : (a b : ℕ) → Facts 13 (a + 3) b → FutureAt (a , b)
future a b h = [] , run a b h , refl

leftFuture : FutureAt (47 , 88)
leftFuture = future 47 88 refl
rightFuture : FutureAt (60 , 1)
rightFuture = future 60 1 refl
diagFuture : FutureAt (47 , 47)
diagFuture = future 47 47 refl
diagPlay = E.receipt diagFuture

only-left : C.Right (47 , 88) → ⊥
only-left r = <-asym {m = 47} {n = 88} (40 , refl) (C.right-order r)
only-right : C.Left (60 , 1) → ⊥
only-right l = <-asym {m = 1} {n = 60} (58 , refl) (C.left-order l)

-- A predicted value must supply its cut warrant AND agree with the
-- typed value actually returned by this complete play.
returned : E.Play → U.Addr × ℕ
returned ρ = E.M.erase (E.M.P.value E.machine ρ)

Prediction : (x : C.Point) → FutureAt x → Type
Prediction (a , b) u = Σ[ n ∈ ℕ ] (Facts 13 (a + 3) n × (returned (E.receipt u) ≡ (U.ground 13 (a + 3) , n)))

module Authority (J : ℕ → ℕ → ℕ → Type) (row : Formation.Cut.Env J RP.Γ (U.registers RP.Swap.row)) where
  private module Machine = Plays.At J RP.formation RP.Swap.row row []
  ticket : (x : C.Point) (u : Machine.Future (Plays.words (C.encode x))) → J 13 (fst x + 3) (snd x)
  ticket (a , b) u = snd (snd (snd (snd (fst (Machine.executable (a ∷ b ∷ [])) u)))) .fst

certify = Authority.ticket Facts env

-- Before the two new facts were admitted the upper chart already had
-- this run. Neither the diagonal conflict nor the lower run could occur.
module Prior = Plays.At (RP.Allowed RP.Swap.fs) RP.formation RP.Swap.row RP.swap-rows []
prior-left : Prior.Future (47 ∷ 88 ∷ [])
prior-left = [] , RP.swap-play , refl
prior-no-diagonal : Prior.Future (47 ∷ 47 ∷ []) → ⊥
prior-no-diagonal u = false≢true (Authority.ticket (RP.Allowed RP.Swap.fs) RP.swap-rows (47 , 47) u)
prior-no-right : Prior.Future (60 ∷ 1 ∷ []) → ⊥
prior-no-right u = false≢true (Authority.ticket (RP.Allowed RP.Swap.fs) RP.swap-rows (60 , 1) u)

private
  result-at : (a b : ℕ) (rest : U.Words) (ρ : E.Play) → E.fields ρ ≡ a ∷ b ∷ rest →
              returned ρ ≡ (U.ground 13 (a + 3) , b)
  result-at a b rest (c , (x , h) , c′ , (y , h′) , w , v , end) p i =
    U.ground 13 (U.registers (p i) 0 + 3) , U.registers (p i) 1

actual : (x : C.Point) (u : FutureAt x) → returned (E.receipt u) ≡ (U.ground 13 (fst x + 3) , snd x)
actual (a , b) (rest , ρ , p) = result-at a b rest ρ p

left-code right-code : S.Term 2
left-code = S.add (S.var Fin.zero) (S.var (Fin.suc Fin.zero))
right-code = S.var (Fin.suc Fin.zero)

Forecast : C.Point → Type
Forecast x = (u : FutureAt x) → Prediction x u
module Glue = Push.Sections Forecast

left : (l : C.Point) → Forecast (C.L l)
left l u = S.eval left-code (C.encode l) , certify (C.L l) u , actual (C.L l) u
right : (r : C.Point) → Forecast (C.R r)
right r u = S.eval right-code (C.encode r) , certify (C.R r) u , actual (C.R r) u

local : Glue.Data
local = left , right , join
  where
  join : (n : ℕ) → PathP (λ i → Forecast (Push.seamPath n i)) (left (n , 0)) (right (0 , n))
  join n i u = snd x , certify x u , actual x u where x = Push.seamPath n i

glued : Glue.Global
glued = Glue.glue local
agrees : Glue.restrict glued ≡ local
agrees = Glue.restrict-glue local

-- The laws apply to every raw register vector passed to the authored
-- chart interpreter, with its actual execution under the resulting cut.
module Native (chart : S.Chart 2 2) (term : S.Term 2) where
  AgreesAt : C.Registers → Type
  AgreesAt v = (u : FutureAt (C.decode (S.act chart v))) →
    fst (glued (C.decode (S.act chart v)) u) ≡ S.eval term v

  all-rows : ((p : C.Point) → AgreesAt (C.encode p)) → (v : C.Registers) → AgreesAt v
  all-rows h v = subst AgreesAt (C.encode-decode v) (h (C.decode v))

left-chart : (v : C.Registers) → Native.AgreesAt S.left left-code v
left-chart = Native.all-rows S.left left-code (λ p u i → fst (agrees i .fst p u))
right-chart : (v : C.Registers) → Native.AgreesAt S.right right-code v
right-chart = Native.all-rows S.right right-code (λ p u i → fst (agrees i .snd .fst p u))

left-value : fst (glued (47 , 88) leftFuture) ≡ 88
left-value i = fst ((agrees i .fst) (47 , 41) leftFuture)
right-value : fst (glued (60 , 1) rightFuture) ≡ 1
right-value i = fst ((agrees i .snd .fst) (59 , 1) rightFuture)
diagonal-value : fst (glued (47 , 47) diagFuture) ≡ 47
diagonal-value i = fst ((agrees i .snd .fst) (0 , 47) diagFuture)

-- Change only the right chart's diagonal prediction, preserving its
-- off-diagonal forecasts. Both sides then see exactly the same run.
changed : C.Point → ℕ
changed (zero , b) = suc b
changed (suc a , b) = b

private
  equal-nat : (a b : ℕ) → (a == b) ≡ true → a ≡ b
  equal-nat zero zero h = refl
  equal-nat zero (suc _) h = rec (false≢true h)
  equal-nat (suc _) zero h = rec (false≢true h)
  equal-nat (suc a) (suc b) h = cong suc (equal-nat a b h)

  second-match : (s t : Bool) → ((s and t) or false) ≡ true → t ≡ true
  second-match false t h = rec (false≢true h)
  second-match true false h = h
  second-match true true h = refl

-- The old cut's only fact rooted at 13 required reply 88 at key 50.
-- A diagonal play with reply 88 would instead request key 91.
prior-no-overlap : (n : ℕ) → Prior.Future (n ∷ n ∷ []) → ⊥
prior-no-overlap n u = false≢true (subst (λ v → RP.Allowed RP.Swap.fs 13 (v + 3) v) candidate witness)
  where
  witness = Authority.ticket (RP.Allowed RP.Swap.fs) RP.swap-rows (n , n) u
  candidate = equal-nat n 88 (second-match ((n + 3) == 50) (n == 88) witness)

-- Both local numeric forecasts had a common interpretation before growth.
prior-global : (x : C.Point) → Prior.Future (Plays.words (C.encode x)) → ℕ
prior-global x _ = snd x
prior-agrees-left : ∀ l u → prior-global (C.L l) u ≡ S.eval left-code (C.encode l)
prior-agrees-left l u = refl
prior-agrees-right : ∀ r u → prior-global (C.R r) u ≡ changed r
prior-agrees-right (zero , b) u = rec (prior-no-overlap b u)
prior-agrees-right (suc a , b) u = refl

no-extension : (g : (x : C.Point) → FutureAt x → ℕ) →
  ((l : C.Point) (u : FutureAt (C.L l)) → g (C.L l) u ≡ S.eval left-code (C.encode l)) →
  ((r : C.Point) (u : FutureAt (C.R r)) → g (C.R r) u ≡ changed r) → ⊥
no-extension g l r = ¬m<m {m = 47} (subst (47 <_) (sym clash) ≤-refl)
  where
  clash : 47 ≡ 48
  clash = sym (l (47 , 0) diagFuture) ∙ r (0 , 47) diagFuture

private
  alternatives : (s t : Bool) → (s or t) ≡ true → (s ≡ true) ⊎ (t ≡ true)
  alternatives false t h = inr h
  alternatives true t h = inl refl

  second : (s t : Bool) → (s and t) ≡ true → t ≡ true
  second false t h = rec (false≢true h)
  second true t h = h

  diagonal-grant : (n : ℕ) → Facts 13 (n + 3) n → n ≡ 47
  diagonal-grant n h with alternatives (((n + 3) == 50) and (n == 47)) _ h
  ... | inl at47 = equal-nat n 47 (second ((n + 3) == 50) (n == 47) at47)
  ... | inr later with alternatives (((n + 3) == 63) and (n == 1)) _ later
  ...   | inl at1 = rec (false≢true (subst (λ v → Facts 13 (v + 3) v) (equal-nat n 1 (second _ _ at1)) h))
  ...   | inr old = rec (false≢true (subst (λ v → Facts 13 (v + 3) v) (equal-nat n 88 (second-match _ _ old)) h))

  Closed : ℕ → ℕ → Type
  Closed a b = Σ[ rest ∈ U.Words ] E.F.Complete RP.receiver RP.Swap.row (a ∷ b ∷ rest)

  -- The terminal instruction consumes no further fields. In the only
  -- remaining case the sole non-unit evidence is the selected ground fact.
  one-closed : (a b : ℕ) → isProp (Closed a b)
  one-closed a b ([] , c) ([] , d) i = [] , tt* , tt* , (tt* , tt* , tt*) , fact-path i , (tt* , tt* , tt*) , tt*
    where fact-path = isSetBool _ _ (snd (snd (snd c)) .fst) (snd (snd (snd d)) .fst)
  one-closed a b ((_ ∷ _) , c) d = rec (lower (snd (snd (snd (snd c)))))
  one-closed a b ([] , c) ((_ ∷ _) , d) = rec (lower (snd (snd (snd (snd d)))))

one-future : (x : C.Point) → isProp (FutureAt x)
one-future (a , b) = isOfHLevelRespectEquiv 1 (invEquiv (E.executable (a ∷ b ∷ []))) (one-closed a b)

diagonal-center : isContr (Σ[ n ∈ ℕ ] FutureAt (n , n))
diagonal-center .fst = 47 , diagFuture
diagonal-center .snd (n , u) = Σ≡Prop (λ v → one-future (v , v)) (sym (diagonal-grant n (certify (n , n) u)))
