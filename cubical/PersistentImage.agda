{-# OPTIONS --cubical --safe --guardedness #-}
module PersistentImage where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; iso; compIso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤SumLeft; ≤SumRight; suc-≤-suc)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv; Σ-cong-iso-fst)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
import ResidentLanguage

open Iso

-- Paste two compatible homotopies; the square has f (p ∙ q) on its
-- first face and p′ ∙ q′ on its second face, without asserting that
-- f preserves the chosen composite on the nose.
paste : ∀ {a b} {A : Type a} {B : Type b} (f : A → B)
        {x y z : A} {x′ y′ z′ : B}
        {p : x ≡ y} {q : y ≡ z} {p′ : x′ ≡ y′} {q′ : y′ ≡ z′}
        {L : f x ≡ x′} {M : f y ≡ y′} {N : f z ≡ z′} →
        PathP (λ i → f (p i) ≡ p′ i) L M →
        PathP (λ i → f (q i) ≡ q′ i) M N →
        PathP (λ i → f ((p ∙ q) i) ≡ (p′ ∙ q′) i) L N
paste f {p = p} {q} {p′} {q′} {L} P Q i j =
  hcomp (λ k → λ { (i = i0) → L j
                 ; (i = i1) → Q k j
                 ; (j = i0) → f (compPath-filler p q k i)
                 ; (j = i1) → compPath-filler p′ q′ k i })
        (P i j)

Thread : ∀ {k} → Type k → Type k
Thread A = Σ[ a ∈ (ℕ → A) ] ((n : ℕ) → a (suc n) ≡ a n)

constThread : ∀ {k} {A : Type k} → A → Thread A
constThread a = (λ _ → a) , (λ _ → refl)

-- Every potentially nonconstant spine of head receipts contracts to its
-- first receipt, coherently with all the spine's original edge witnesses.
threadIso : ∀ {k} {A : Type k} → Iso A (Thread A)
fun threadIso = constThread
inv threadIso t = t .fst zero
leftInv threadIso a = refl
rightInv threadIso (a , edges) i = (λ n → stem n i) ,
  (λ n j → compPath-filler (stem n) (sym (edges n)) (~ j) i)
  where
  stem : (n : ℕ) → a 0 ≡ a n
  stem zero = refl
  stem (suc n) = stem n ∙ sym (edges n)

module Graph {s r : Level} (S : Type s) (R : S → Type r) (N : (x : S) → R x → S) where
  Cut : ℕ → S → Type r
  Cut zero x = Unit*
  Cut (suc n) x = Σ[ u ∈ R x ] Cut n (N x u)

  restrict : (n : ℕ) (x : S) → Cut (suc n) x → Cut n x
  restrict zero x c = tt*
  restrict (suc n) x (u , v) = u , restrict n (N x u) v

  Cone : S → Type r
  Cone x = Σ[ c ∈ ((n : ℕ) → Cut n x) ] ((n : ℕ) → restrict n x (c (suc n)) ≡ c n)

  Rest : (x : S) → Thread (R x) → Type r
  Rest x (a , e) = Σ[ v ∈ ((n : ℕ) → Cut n (N x (a n))) ]
     ((n : ℕ) → PathP (λ i → Cut n (N x (e n i)))
       (restrict n (N x (a (suc n))) (v (suc n))) (v n))

  split : (x : S) → Iso (Σ (Thread (R x)) (Rest x)) (Cone x)
  fun (split x) ((a , e) , (v , d)) .fst zero = tt*
  fun (split x) ((a , e) , (v , d)) .fst (suc n) = a n , v n
  fun (split x) ((a , e) , (v , d)) .snd zero = refl
  fun (split x) ((a , e) , (v , d)) .snd (suc n) i = e n i , d n i
  inv (split x) (c , h) = ((λ n → c (suc n) .fst) , λ n i → h (suc n) i .fst) ,
                           ((λ n → c (suc n) .snd) , λ n i → h (suc n) i .snd)
  leftInv (split x) t = refl
  rightInv (split x) (c , h) i .fst zero = tt*
  rightInv (split x) (c , h) i .fst (suc n) = c (suc n)
  rightInv (split x) (c , h) i .snd zero = refl
  rightInv (split x) (c , h) i .snd (suc n) = h (suc n)

  unfold : (x : S) → Iso (Σ[ a ∈ R x ] Cone (N x a)) (Cone x)
  unfold x = compIso (Σ-cong-iso-fst {B = Rest x} threadIso) (split x)

  record Session (x : S) : Type r where
    coinductive
    field
      receipt : R x
      later : Session (N x receipt)
  open Session

  restore : (x : S) → Cone x → Session x
  receipt (restore x t) = inv (unfold x) t .fst
  later (restore x t) = restore _ (inv (unfold x) t .snd)

  observe : (n : ℕ) {x : S} → Session x → Cut n x
  observe zero t = tt*
  observe (suc n) t = receipt t , observe n (later t)

  observe-edge : (n : ℕ) {x : S} (t : Session x) → restrict n x (observe (suc n) t) ≡ observe n t
  observe-edge zero t = refl
  observe-edge (suc n) t i = receipt t , observe-edge n (later t) i

  pack : {x : S} → Session x → Cone x
  pack t = (λ n → observe n t) , λ n → observe-edge n t

  pack-step : {x : S} (t : Session x) → pack t ≡ fun (unfold x) (receipt t , pack (later t))
  pack-step t i .fst zero = tt*
  pack-step t i .fst (suc n) = receipt t , observe n (later t)
  pack-step t i .snd zero = refl
  pack-step t i .snd (suc n) j = receipt t , observe-edge n (later t) j

  step : ∀ {x y} (p : x ≡ y) (t : Session y) (c : Cone x) →
         PathP (λ i → Cone (p i)) c (pack t) →
         PathP (λ i → Σ[ a ∈ R (p i) ] Cone (N (p i) a))
           (inv (unfold x) c) (receipt t , pack (later t))
  step {y = y} p t c h = _▷_ {A = λ i → Σ[ a ∈ R (p i) ] Cone (N (p i) a)}
    (λ i → inv (unfold (p i)) (h i))
    (cong (inv (unfold y)) (pack-step t) ∙ leftInv (unfold y) (receipt t , pack (later t)))

  realise : ∀ {x y} (p : x ≡ y) (t : Session y) (c : Cone x) →
            PathP (λ i → Cone (p i)) c (pack t) → PathP (λ i → Session (p i)) (restore x c) t
  receipt (realise p t c h i) = step p t c h i .fst
  later (realise p t c h i) = realise (λ j → N (p j) (step p t c h j .fst)) (later t)
     (inv (unfold (p i0)) c .snd) (λ j → step p t c h j .snd) i

  restore-pack : ∀ {x} (t : Session x) → restore x (pack t) ≡ t
  restore-pack t = realise refl t (pack t) refl

  -- Rebuild each observation, together with the square identifying its
  -- given restriction path. The latter component matters for higher receipts.
  recover-prefix : (n : ℕ) (x : S) (c : Cone x) → pack (restore x c) .fst n ≡ c .fst n
  recover-prefix zero x c = refl
  recover-prefix (suc n) x c = (λ i → a , recover-prefix n (N x a) v i) ∙ (λ i → rightInv (unfold x) c i .fst (suc n))
    where a = inv (unfold x) c .fst
          v = inv (unfold x) c .snd

  recover-edge : (n : ℕ) (x : S) (c : Cone x) →
      PathP (λ i → restrict n x (recover-prefix (suc n) x c i) ≡ recover-prefix n x c i) (pack (restore x c) .snd n) (c .snd n)
  recover-edge zero x c i j = tt*
  recover-edge (suc n) x c =
    paste (restrict (suc n) x)
      {p = λ i → a , recover-prefix (suc n) (N x a) v i} {q = λ i → eta i .fst (suc (suc n))}
      {p′ = λ i → a , recover-prefix n (N x a) v i} {q′ = λ i → eta i .fst (suc n)}
      (λ i j → a , recover-edge n (N x a) v i j)
      (λ i j → eta i .snd (suc n) j)
    where a = inv (unfold x) c .fst
          v = inv (unfold x) c .snd
          eta = rightInv (unfold x) c

  reconstruct : (x : S) (c : Cone x) → pack (restore x c) ≡ c
  reconstruct x c i .fst n = recover-prefix n x c i
  reconstruct x c i .snd n = recover-edge n x c i

  session-limit : (x : S) → Iso (Session x) (Cone x)
  session-limit x = iso pack (restore x) (reconstruct x) restore-pack

module Persistent {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module M = ResidentLanguage.Machine X F gate
  open M

  -- A static leaf identifies the branches taken. Received values are
  -- variables in its telescope. The leaf label need not encode them.
  Leaf : ∀ {G Γ x A} → Body {G} Γ x A → Type₀
  Leaf (finish _) = Unit
  Leaf (choose _ arms) = Σ[ bit ∈ Bool ] Leaf (arms bit)
  Leaf (demand _ _ _ k) = Leaf k

  record Exit (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    constructor exits
    field
      Store : Type ℓ
      telescope : Con Store
      place : Store → X
      placeTerm : Tm Store (λ _ → X) place
      val : (d : Store) → A (place d)
      valTerm : Tm Store (λ d → A (place d)) val
  open Exit

  exitAt : ∀ {G Γ x A} (b : Body {G} Γ x A) → Tm G (λ _ → X) x → Leaf b → Exit A
  exitAt {G} {Γ} {x} (finish t) here tt = exits G Γ x here (meaning t) t
  exitAt (choose _ arms) here (bit , l) = exitAt (arms bit) here l
  exitAt (demand _ _ route k) here l = exitAt k route l

  record Turn {G : Type ℓ} (Γ : Con G) (x : G → X) : Type (ℓ-suc ℓ) where
    field
      family : X → Type ℓ
      instruction : Tm G (λ _ → X) x
      familyTy : Ty One (λ z → family (snd z))
      word : Body Γ x family
  open Turn

  asImage : ∀ {G Γ x} (t : Turn {G} Γ x) → Image Γ (family t)
  asImage {x = x} t = archive x (instruction t) (familyTy t) (word t)

  selected : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → Leaf b
  selected (finish t) g _ = tt
  selected (choose c arms) g ρ = lower (meaning c g) , selected (arms (lower (meaning c g))) g ρ
  selected (demand _ _ _ k) g (v , tail) = selected k (g , v) tail

  storeAt : ∀ {G Γ x A} (b : Body {G} Γ x A) (here : Tm G (λ _ → X) x)
    (g : G) (ρ : Run b g) → Store (exitAt b here (selected b g ρ))
  storeAt (finish _) here g ρ = g
  storeAt (choose c arms) here g ρ = storeAt (arms (lower (meaning c g))) here g ρ
  storeAt (demand _ _ route k) here g (v , tail) = storeAt k route (g , v) tail

  reaches-cut : ∀ {G Γ x A} (b : Body {G} Γ x A) (here : Tm G (λ _ → X) x)
    (g : G) (ρ : Run b g) → place (exitAt b here (selected b g ρ)) (storeAt b here g ρ) ≡ stop b g ρ
  reaches-cut (finish _) here g ρ = refl
  reaches-cut (choose c arms) here g ρ = reaches-cut (arms (lower (meaning c g))) here g ρ
  reaches-cut (demand _ _ route k) here g (v , tail) = reaches-cut k route (g , v) tail

  returns-value : ∀ {G Γ x A} (b : Body {G} Γ x A) (here : Tm G (λ _ → X) x)
    (g : G) (ρ : Run b g) →
    PathP (λ i → A (reaches-cut b here g ρ i))
          (val (exitAt b here (selected b g ρ)) (storeAt b here g ρ)) (result b g ρ)
  returns-value (finish _) here g ρ = refl
  returns-value (choose c arms) here g ρ = returns-value (arms (lower (meaning c g))) here g ρ
  returns-value (demand _ _ route k) here g (v , tail) = returns-value k route (g , v) tail

  -- Publish the return as a new object-language declaration as well. Its
  -- type is obtained by an explicit substitution into the result family.
  module After {G Γ x} (t : Turn {G} Γ x) (l : Leaf (word t)) where
    exit = exitAt (word t) (instruction t) l
    Environment = Σ (Store exit) (λ d → family t (place exit d))
    context : Con Environment
    context = extend (telescope exit) (tyInst (familyTy t) (cons forget (placeTerm exit)))
    world : Environment → X
    world d = place exit (fst d)

  record Live {G : Type ℓ} (Γ : Con G) (x : G → X) : Type (ℓ-suc ℓ) where
    coinductive
    field
      turn : Turn Γ x
      continueAt : (l : Leaf (word turn)) → Live (After.context turn l) (After.world turn l)
  open Live public

  -- Guarded source generation from a typed state machine. Its transition
  -- selects a state at the exit telescope, before any future observations.
  module Unfold {k : Level} (State : {G : Type ℓ} → (Γ : Con G) → (G → X) → Type k)
    (emit : ∀ {G Γ x} → State {G} Γ x → Turn Γ x)
    (step : ∀ {G Γ x} (z : State {G} Γ x) (l : Leaf (word (emit z))) →
            State (After.context (emit z) l) (After.world (emit z) l)) where

    publish : ∀ {G Γ x} → State {G} Γ x → Live Γ x
    turn (publish z) = emit z
    continueAt (publish z) l = publish (step z l)

  Receipt : ∀ {G Γ x} → Live {G} Γ x → G → Type ℓ
  Receipt s g = Run (word (turn s)) g

  module Yield {G Γ x} (s : Live {G} Γ x) (g : G) (ρ : Receipt s g) where
    t = turn s
    b = word t
    leaf = selected b g ρ
    open After t leaf using (exit; Environment; context; world)
    next = continueAt s leaf
    received : Environment
    received = let d = storeAt b (instruction t) g ρ in d , val exit d
    same-cut : world received ≡ stop b g ρ
    same-cut = reaches-cut b (instruction t) g ρ
    same-return : PathP (λ i → family t (same-cut i)) (snd received) (result b g ρ)
    same-return = returns-value b (instruction t) g ρ

  -- Retain the whole typed source and its environment when freezing at
  -- a cut. Concatenating a suffix needs this particular cursor.
  record Cursor : Type (ℓ-suc ℓ) where
    constructor paused
    field
      {memory} : Type ℓ
      {scope} : Con memory
      {position} : memory → X
      source : Live scope position
      environment : memory
  open Cursor

  held : ∀ {G Γ x} → Live {G} Γ x → G → Cursor
  held = paused

  nextCursor : (c : Cursor) → Receipt (source c) (environment c) → Cursor
  nextCursor c ρ = paused (Yield.next (source c) (environment c) ρ)
                          (Yield.received (source c) (environment c) ρ)

  -- A recursive projection requires crossing a yield with a successful
  -- receipt. Ground the observation graph in the actual open source.
  module Runs = Graph Cursor (λ c → Receipt (source c) (environment c)) nextCursor

  Session : ∀ {G Γ x} → Live {G} Γ x → G → Type ℓ
  Session s g = Runs.Session (held s g)

  open Runs.Session public using (receipt; later)

  Cut : ∀ {G Γ x} → ℕ → Live {G} Γ x → G → Type ℓ
  Cut n s g = Runs.Cut n (held s g)

  observe : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n : ℕ) → Session s g → Cut n s g
  observe n h = Runs.observe n h

  restrict : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n : ℕ) → Cut (suc n) s g → Cut n s g
  restrict {s = s} {g} n = Runs.restrict n (held s g)

  consistent : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n : ℕ) (h : Session s g) →
               restrict n (observe (suc n) h) ≡ observe n h
  consistent n h = Runs.observe-edge n h

  -- A family of prefixes, with the paths certifying their compatibility,
  -- completely determines a session. The inverse round trip recovers the
  -- paths as well as the prefixes, even for a higher receipt type.
  Tower : ∀ {G Γ x} → Live {G} Γ x → G → Type ℓ
  Tower s g = Σ[ view ∈ ((n : ℕ) → Cut n s g) ]
                ((n : ℕ) → restrict n (view (suc n)) ≡ view n)

  session-limit : ∀ {G Γ x} (s : Live {G} Γ x) (g : G) → Session s g ≃ Tower s g
  session-limit s g = isoToEquiv (Runs.session-limit (held s g))

  observations-extensional : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (h k : Session s g) →
    Runs.pack h ≡ Runs.pack k → h ≡ k
  observations-extensional {s = s} {g} h k agree =
    sym (Runs.restore-pack h) ∙ cong (Runs.restore (held s g)) agree ∙ Runs.restore-pack k

  cutAt : ℕ → Cursor → Type ℓ
  cutAt n c = Cut n (source c) (environment c)

  checkpoint : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n : ℕ) → Cut n s g → Cursor
  checkpoint {s = s} {g} zero _ = paused s g
  checkpoint (suc n) (ρ , rest) = checkpoint n rest

  decompose : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n m : ℕ) → Cut (n + m) s g →
    Σ[ prefix ∈ Cut n s g ] cutAt m (checkpoint n prefix)
  decompose zero m history = tt* , history
  decompose (suc n) m (ρ , rest) = let pre , post = decompose n m rest in (ρ , pre) , post

  rejoin : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n m : ℕ) →
    (Σ[ prefix ∈ Cut n s g ] cutAt m (checkpoint n prefix)) → Cut (n + m) s g
  rejoin zero m (_ , post) = post
  rejoin (suc n) m ((ρ , pre) , post) = ρ , rejoin n m (pre , post)

  freeze-thaw : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n m : ℕ)
    (history : Cut (n + m) s g) → rejoin n m (decompose n m history) ≡ history
  freeze-thaw zero m history = refl
  freeze-thaw (suc n) m (ρ , rest) i = ρ , freeze-thaw n m rest i

  thaw-freeze : ∀ {G Γ x} {s : Live {G} Γ x} {g : G} (n m : ℕ)
    (parts : Σ[ pre ∈ Cut n s g ] cutAt m (checkpoint n pre)) → decompose n m (rejoin n m parts) ≡ parts
  thaw-freeze zero m (tt* , post) = refl
  thaw-freeze (suc n) m ((ρ , pre) , post) i =
    let h , t = thaw-freeze n m (pre , post) i in (ρ , h) , t

  checkpoint-adequacy : ∀ {G Γ x} (s : Live {G} Γ x) (g : G) (n m : ℕ) →
    Cut (n + m) s g ≃ (Σ[ pre ∈ Cut n s g ] cutAt m (checkpoint n pre))
  checkpoint-adequacy s g n m =
    isoToEquiv (iso (decompose n m) (rejoin n m) (thaw-freeze n m) (freeze-thaw n m))

  -- Observe protocol plays at every turn. Decoding a play determines the
  -- next source and environment in which the remaining plays take place.
  PlayCut : ∀ {G Γ x} → ℕ → Live {G} Γ x → G → Type ℓ
  PlayCut zero s g = Unit*
  PlayCut (suc n) s g =
    let b = word (turn s) in Σ[ α ∈ P.Play (denote b g) ]
      PlayCut n (Yield.next s g (decode b g α)) (Yield.received s g (decode b g α))

  play-adequacy : ∀ {G Γ x} (n : ℕ) (s : Live {G} Γ x) (g : G) → Cut n s g ≃ PlayCut n s g
  play-adequacy zero s g = idEquiv _
  play-adequacy (suc n) s g = Σ-cong-equiv (run-adequacy b g) (λ ρ →
    compEquiv (play-adequacy n (Yield.next s g ρ) (Yield.received s g ρ))
              (pathToEquiv (cong rest (sym (decode-encode b g ρ)))))
    where
    b = word (turn s)
    rest : Receipt s g → Type ℓ
    rest ρ = PlayCut n (Yield.next s g ρ) (Yield.received s g ρ)

  -- A syntactic bound on remote requests between two successive yields.
  bound : ∀ {G Γ x A} → Body {G} Γ x A → ℕ
  bound (finish _) = zero
  bound (choose _ arms) = bound (arms true) + bound (arms false)
  bound (demand _ _ _ k) = suc (bound k)

  requests : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → ℕ
  requests (finish _) g _ = zero
  requests (choose c arms) g ρ = requests (arms (lower (meaning c g))) g ρ
  requests (demand _ _ _ k) g (v , tail) = suc (requests k (g , v) tail)

  finite-turn : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : Run b g) → requests b g ρ ≤ bound b
  finite-turn (finish _) g _ = ≤-refl
  finite-turn (choose c arms) g ρ with lower (meaning c g)
  ... | true = ≤-trans (finite-turn (arms true) g ρ) ≤SumLeft
  ... | false = ≤-trans (finite-turn (arms false) g ρ) ≤SumRight
  finite-turn (demand _ _ _ k) g (v , tail) = suc-≤-suc (finite-turn k (g , v) tail)
