{-# OPTIONS --cubical --safe --guardedness #-}
module ProductiveCofinality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; max)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-trans; zero-≤; ≤-sucℕ;
  left-≤-max; right-≤-max; ≤Dec; ≤-antisym; suc-≤-suc; pred-≤-pred; <-weaken; ¬-<-zero; ¬m<m; <-asym')
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
import Cubical.Data.Nat.Order.Recursive as Rec
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import PersistentImage

-- clock t counts the source steps visible by receiving tick t. Multiple
-- receiving ticks may reveal the same prefix; a batch can reveal many.
Cofinal : (ℕ → ℕ) → Type
Cofinal clock = (n : ℕ) → Σ[ t ∈ ℕ ] n ≤ clock t

Advances : (ℕ → ℕ) → Type
Advances clock = (t : ℕ) → Σ[ u ∈ ℕ ] ((t < u) × (clock t < clock u))

Monotone : (ℕ → ℕ) → Type
Monotone c = ∀ {i j} → i ≤ j → c i ≤ c j

next-visible : ∀ {c} → Monotone c → Cofinal c → Advances c
next-visible {c} mono cover t =
  max (suc t) u , left-≤-max {m = suc t} {n = u} , ≤-trans reached (mono (right-≤-max {n = u} {m = suc t}))
  where
  u = cover (suc (c t)) .fst
  reached = cover (suc (c t)) .snd

cover-by-advancing : ∀ {c} → Advances c → Cofinal c
cover-by-advancing advance zero = zero , zero-≤
cover-by-advancing advance (suc n) with cover-by-advancing advance n
... | t , reached with advance t
...   | u , elapsed , grew = u , ≤-trans (suc-≤-suc reached) grew

-- Resampling an already refoliated image retains unbounded finite
-- observation exactly when each intermediate clock does.
compose : ∀ {c d} → Monotone c → Cofinal c → Cofinal d → Cofinal (λ t → c (d t))
compose mono outer inner n with outer n
... | t , enough with inner t
...   | u , reached = u , ≤-trans enough (mono reached)

factor : ∀ {c d} → Monotone c → Cofinal (λ t → c (d t)) → Cofinal c × Cofinal d
factor {c} {d} mono both = outer , inner
  where
  outer : Cofinal c
  outer n = d (both n .fst) , both n .snd

  inner : Cofinal d
  inner n = t , <-asym' (λ short → ¬m<m (≤-trans grew (mono (<-weaken short))))
    where
    t = both (suc (c n)) .fst
    grew = both (suc (c n)) .snd

-- Choose the first sufficient receiving tick. Cofinality supplies a finite
-- search bound. The resulting deadline is independent of that choice and
-- is left adjoint to the clock, including when the clock has long flat parts.
module Deadlines {c : ℕ → ℕ} (monotone : Monotone c) (cover : Cofinal c) where
  private
    rec-order : (m n : ℕ) → m ≤ n → m Rec.≤ n
    rec-order zero n h = tt
    rec-order (suc m) zero h = Empty.rec (¬-<-zero h)
    rec-order (suc m) (suc n) h = rec-order m n (pred-≤-pred h)

    found : (n : ℕ) → Σ ℕ (Rec.Minimal.Least (λ t → n ≤ c t))
    found n = Rec.Minimal.→Least (λ t → ≤Dec n (c t)) (cover n)

  first : ℕ → ℕ
  first n = found n .fst

  sufficient : (n : ℕ) → n ≤ c (first n)
  sufficient n = found n .snd .fst

  earliest : (n t : ℕ) → n ≤ c t → first n ≤ t
  earliest n t enough = <-asym' (λ early →
    found n .snd .snd t (rec-order (suc t) (first n) early) enough)

  by-deadline : (n t : ℕ) → first n ≤ t → n ≤ c t
  by-deadline n t elapsed = ≤-trans (sufficient n) (monotone elapsed)

  first-monotone : Monotone first
  first-monotone {i} {j} h = earliest i (first j) (≤-trans h (sufficient j))

  canonical : Cofinal c
  canonical n = first n , sufficient n

module Relay {c d : ℕ → ℕ} (c-mono : Monotone c) (d-mono : Monotone d)
             (c-live : Cofinal c) (d-live : Cofinal d) where
  module C = Deadlines c-mono c-live
  module D = Deadlines d-mono d-live
  module Both = Deadlines {c = λ t → c (d t)} (λ p → c-mono (d-mono p)) (compose c-mono c-live d-live)

  -- The optimal query deadline through two independent retimings is the
  -- optimal outer deadline pulled back through the optimal inner deadline.
  earliest-composes : (n : ℕ) → Both.first n ≡ D.first (C.first n)
  earliest-composes n = ≤-antisym
    (Both.earliest n (D.first (C.first n)) (C.by-deadline n _ (D.sufficient (C.first n))))
    (D.earliest (C.first n) (Both.first n) (C.earliest n _ (Both.sufficient n)))

module Read {s r : Level} (S : Type s) (R : S → Type r) (N : (x : S) → R x → S) where
  module G = PersistentImage.Graph S R N

  trim : ∀ n m {x} → n ≤ m → G.Cut m x → G.Cut n x
  trim zero m z w = tt*
  trim (suc n) zero z w = Empty.rec (¬-<-zero z)
  trim (suc n) (suc m) z (a , w) = a , trim n m (pred-≤-pred z) w

  trim-observe : ∀ n m {x} (z : n ≤ m) (h : G.Session x) →
    trim n m z (G.observe m h) ≡ G.observe n h
  trim-observe zero m z h = refl
  trim-observe (suc n) zero z h = Empty.rec (¬-<-zero z)
  trim-observe (suc n) (suc m) z h i =
    G.Session.receipt h , trim-observe n m (pred-≤-pred z) (G.Session.later h) i

  -- A reader specifies its actual receiving deadline for each requested
  -- source cut, and can only inspect the sample available at that deadline.
  record Reader (clock : ℕ → ℕ) (x : S) : Type r where
    field
      deadline : ℕ → ℕ
      read : (n : ℕ) → G.Cut (clock (deadline n)) x → G.Cut n x
      correct : (n : ℕ) (h : G.Session x) →
        read n (G.observe (clock (deadline n)) h) ≡ G.observe n h

  reader : ∀ {c x} → Cofinal c → Reader c x
  Reader.deadline (reader cover) n = cover n .fst
  Reader.read (reader cover) n = trim n _ (cover n .snd)
  Reader.correct (reader cover) n = trim-observe n _ (cover n .snd)

-- A single session graph is a complete probe of this progress law. The
-- step at the first position beyond a sampled prefix can independently
-- carry either bit. Other graphs may have predictable, redundant replies.
module BinaryProbe where
  module B = Read Unit (λ _ → Bool) (λ _ _ → tt)
  open B.G using (Session; Cut; observe)
  open Session

  dark : Session tt
  receipt dark = false
  later dark = dark

  pulse : ℕ → Session tt
  receipt (pulse zero) = true
  receipt (pulse (suc k)) = false
  later (pulse zero) = dark
  later (pulse (suc k)) = pulse k

  hidden : (n k : ℕ) → n ≤ k → observe n dark ≡ observe n (pulse k)
  hidden zero k h = refl
  hidden (suc n) zero h = Empty.rec (¬-<-zero h)
  hidden (suc n) (suc k) h i = false , hidden n k (pred-≤-pred h) i

  revealed : (n k : ℕ) → k < n → observe n dark ≡ observe n (pulse k) → ⊥
  revealed zero k h = Empty.rec (¬-<-zero h)
  revealed (suc n) zero h p = false≢true (cong fst p)
  revealed (suc n) (suc k) h p = revealed n k (pred-≤-pred h) (cong snd p)

  deadline-sufficient : ∀ {c} (r : B.Reader c tt) (n : ℕ) → n ≤ c (B.Reader.deadline r n)
  deadline-sufficient {c} r n = <-asym' λ short →
    revealed n k short (sym (correct n dark) ∙ cong (read n) (hidden k k ≤-refl)
                          ∙ correct n (pulse k))
    where
    open B.Reader r
    k = c (deadline n)

  necessary : ∀ {c} → B.Reader c tt → Cofinal c
  necessary r n = B.Reader.deadline r n , deadline-sufficient r n

  -- Even inspecting all the samples jointly cannot recover this bit if
  -- every receiving tick remains below one fixed source horizon.
  Samples = λ (c : ℕ → ℕ) → (t : ℕ) → Cut (c t) tt
  sample : (c : ℕ → ℕ) → Session tt → Samples c
  sample c h t = observe (c t) h

  bounded-obstruction : (c : ℕ → ℕ) (k : ℕ) → ((t : ℕ) → c t ≤ k) →
    (decode : Samples c → Cut (suc k) tt) →
    ((h : Session tt) → decode (sample c h) ≡ observe (suc k) h) → ⊥
  bounded-obstruction c k bound decode ok = revealed (suc k) k ≤-refl
    (sym (ok dark) ∙ cong decode (funExt (λ t → hidden (c t) k (bound t))) ∙ ok (pulse k))

-- This clock begins emitting at the first true condition supplied by a
-- resident. Each finite timestamp is computable by looking at a finite
-- prefix of its condition stream.
module Gated where
  Future = ℕ → Bool

  tail : Future → Future
  tail b n = b (suc n)

  tick : Future → ℕ → ℕ
  tick b zero = zero
  tick b (suc n) with b zero
  ... | false = tick (tail b) n
  ... | true = suc n

  advances-one : (b : Future) (n : ℕ) → tick b n ≤ tick b (suc n)
  advances-one b zero = zero-≤
  advances-one b (suc n) with b zero
  ... | true = ≤-sucℕ
  ... | false = advances-one (tail b) n

  monotone : (b : Future) → Monotone (tick b)
  monotone b {i} {j} (k , bound) = subst (λ j → tick b i ≤ tick b j) bound (step k)
    where
    step : (k : ℕ) → tick b i ≤ tick b (k + i)
    step zero = ≤-refl
    step (suc k) = ≤-trans (step k) (advances-one b (k + i))

  Open : Future → Type
  Open b = Σ[ n ∈ ℕ ] (b n ≡ true)

  on : (b : Future) → b zero ≡ true → (k : ℕ) → tick b (suc k) ≡ suc k
  on b q k with b zero
  ... | true = refl
  ... | false = Empty.rec (false≢true q)

  off : (b : Future) → b zero ≡ false → (k : ℕ) → tick b (suc k) ≡ tick (tail b) k
  off b q k with b zero
  ... | true = Empty.rec (false≢true (sym q))
  ... | false = refl

  always : (b : Future) → b zero ≡ true → Cofinal (tick b)
  always b q n = suc n , subst (n ≤_) (sym (on b q n)) ≤-sucℕ

  view : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  view true = inl refl
  view false = inr refl

  after-open : (t : ℕ) (b : Future) → b t ≡ true → Cofinal (tick b)
  after-open zero b q = always b q
  after-open (suc t) b q n with view (b zero)
  ... | inl z = always b z n
  ... | inr z = suc k , subst (n ≤_) (sym (off b z k)) reached
    where
    k = after-open t (tail b) q n .fst
    reached = after-open t (tail b) q n .snd

  covers : (b : Future) → Open b → Cofinal (tick b)
  covers b (t , q) = after-open t b q

  opening : (b : Future) (k : ℕ) → zero < tick b k → Open b
  opening b zero seen = Empty.rec (¬-<-zero seen)
  opening b (suc k) seen with view (b zero)
  ... | inl z = zero , z
  ... | inr z = suc (found .fst) , found .snd
    where found = opening (tail b) k (subst (zero <_) (off b z k) seen)

  reader-decides-open : ((b : Future) → Dec (BinaryProbe.B.Reader (tick b) tt)) →
                         (b : Future) → Dec (Open b)
  reader-decides-open decide b with decide b
  ... | yes r = yes (opening b (cover .fst) (cover .snd))
    where cover = BinaryProbe.necessary r 1
  ... | no refuse = no (λ hit → refuse (BinaryProbe.B.reader (covers b hit)))

  -- A total decision procedure for productive observation on arbitrary
  -- monotone clocks would decide whether an arbitrary Boolean sequence ever
  -- contains true (the limited principle of omniscience).
  classifier→LPO : ((clock : ℕ → ℕ) → Monotone clock → Dec (BinaryProbe.B.Reader clock tt)) →
                   (b : Future) → Dec (Open b)
  classifier→LPO classify = reader-decides-open (λ b → classify (tick b) (monotone b))
