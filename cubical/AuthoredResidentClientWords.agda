{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentClientWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (and-idem)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty.Base using (rec)
import AuthoredResidentSyntax as F
import AuthoredResidentWords as W
import AuthoredResidentScope as S
import AuthoredResidentPublication as Pub
import AuthoredResidentElaboration as A
import ScopedOperation as O
open S using (Phase; client; provider; Block)

private
  two : ℕ → ℕ
  two n = suc (suc n)

  mode : F.Mode → ℕ
  mode F.scalar = 0
  mode F.packet = 1

-- Support is a property of the actual lexical syntax. A provider can still
-- call any captured operation, branch, or issue arbitrarily many questions.
native : ∀ {p k n} → Block p k n → Bool
native (S.end _) = true
native (S.ask _ t) = native t
native (S.perform _ _ t) = native t
native (S.ifB _ t f) = native t and native f
native {client} (S.local _ _ m t) = native m and native t
native {provider} (S.local _ _ _ _) = false

native-sub : ∀ {p k n m} (σ : F.Subst n m) (t : Block p k n) → native (S.sub σ t) ≡ native t
native-sub σ (S.answer _ _) = refl
native-sub σ (S.method _) = refl
native-sub σ (S.ask _ t) = native-sub (F.lift₂ σ) t
native-sub σ (S.perform _ _ t) = native-sub (F.lift₂ σ) t
native-sub σ (S.ifB _ t f) = cong₂ _and_ (native-sub σ t) (native-sub σ f)
native-sub {client} σ (S.local _ _ m t) = cong₂ _and_ (native-sub (F.lift₂ σ) m) (native-sub σ t)
native-sub {provider} σ (S.local _ _ _ _) = refl

native-publish : ∀ {k n} (t : F.Producer n) (c : Block client (suc k) (suc n)) →
  native (Pub.publish t c) ≡ native c
native-publish (F.offer _ _ a _) c = native-sub (Pub.supply a) c
native-publish (F.askP _ t) c = native-publish t _ ∙ native-sub (F.liftS Pub.skip) c
native-publish (F.ifP _ t f) c = cong₂ _and_ (native-publish t c) (native-publish f c) ∙ and-idem (native c)

private
  exit : ∀ {p n} → S.Exit p n → W.Words → W.Words
  exit (S.report x y) r = W.expr x (W.expr y r)
  exit (S.deliver m) r = W.method m r

emit : ∀ {p k n} → Block p k n → W.Words → W.Words
emit (S.end e) r = 0 ∷ exit e r
emit (S.ask q t) r = 1 ∷ W.wire q (emit t r)
emit (S.perform v a t) r = 2 ∷ W.index v ∷ W.expr a (emit t r)
emit (S.ifB c t f) r = 3 ∷ W.expr c (emit t (emit f r))
emit (S.local s d m t) r = 4 ∷ mode s ∷ W.expr d (emit m (emit t r))

encode : ∀ {p k n} → Block p k n → W.Words
encode b = emit b []

-- Phases, operation addresses and value-slot depths are all inferred while
-- scanning. Recursion on the remaining input bounds every malformed packet.
private
  data Goal : Type where
    E M : ℕ → Goal
    B : Phase → ℕ → ℕ → Goal

  Value : Goal → Type
  Value (E n) = F.Expr n
  Value (M n) = F.Method n
  Value (B p k n) = Block p k n

  Stack : List Goal → Type
  Stack [] = Unit
  Stack (g ∷ gs) = Value g × Stack gs

  variable
    n k : ℕ
    p : Phase
    X : Type

  then? : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  then? nothing _ = nothing
  then? (just x) f = f x

  exits : Phase → ℕ → List Goal → List Goal
  exits client n gs = E n ∷ E n ∷ gs
  exits provider n gs = M n ∷ gs

  stop : (p : Phase) (k n : ℕ) (gs : List Goal) → Stack (exits p n gs) → Stack (B p k n ∷ gs)
  stop client k n gs (x , y , s) = S.answer x y , s
  stop provider k n gs (m , s) = S.method m , s

  scan : (gs : List Goal) → W.Words → (Stack gs → Maybe X) → Maybe X
  scan [] [] f = f tt
  scan (E n ∷ gs) (0 ∷ 0 ∷ r) f = scan gs r (λ s → f (F.lit false , s))
  scan (E n ∷ gs) (0 ∷ 1 ∷ r) f = scan gs r (λ s → f (F.lit true , s))
  scan (E n ∷ gs) (1 ∷ i ∷ r) f = then? (W.slot n i) λ v → scan gs r (λ s → f (F.ref v , s))
  scan (E n ∷ gs) (2 ∷ r) f = scan (E n ∷ E n ∷ E n ∷ gs) r
    (λ { (c , t , u , s) → f (F.mux c t u , s) })
  scan (M n ∷ gs) (0 ∷ r) f = scan (E n ∷ E n ∷ E n ∷ M (two n) ∷ gs) r
    (λ { (d , h , t , m , s) → f (F.askM (F.wire d h t) m , s) })
  scan (M n ∷ gs) (1 ∷ r) f = scan (E n ∷ M n ∷ M n ∷ gs) r
    (λ { (c , t , u , s) → f (F.ifM c t u , s) })
  scan (M n ∷ gs) (2 ∷ r) f = scan (E n ∷ E (two n) ∷ E (two n) ∷ gs) r
    (λ { (a , b , c , s) → f (F.deliver a b c , s) })
  scan (B provider k n ∷ gs) (0 ∷ r) f = scan (M n ∷ gs) r
    (λ { (m , s) → f (S.method m , s) })
  scan (B p k n ∷ gs) (1 ∷ r) f = scan (E n ∷ E n ∷ E n ∷ B p k (two n) ∷ gs) r
    (λ { (d , h , t , b , s) → f (S.ask (F.wire d h t) b , s) })
  scan (B p k n ∷ gs) (2 ∷ i ∷ r) f = then? (W.slot k i) λ v →
    scan (E n ∷ B p k (two n) ∷ gs) r (λ { (a , b , s) → f (S.perform v a b , s) })
  scan (B p k n ∷ gs) (3 ∷ r) f = scan (E n ∷ B p k n ∷ B p k n ∷ gs) r
    (λ { (c , t , u , s) → f (S.ifB c t u , s) })
  scan (B p k n ∷ gs) (4 ∷ 0 ∷ r) f = scan (E n ∷ B provider k (two n) ∷ B p (suc k) n ∷ gs) r
    (λ { (d , m , t , s) → f (S.local F.scalar d m t , s) })
  scan (B p k n ∷ gs) (4 ∷ 1 ∷ r) f = scan (E n ∷ B provider k (two n) ∷ B p (suc k) n ∷ gs) r
    (λ { (d , m , t , s) → f (S.local F.packet d m t , s) })
  scan (B p k n ∷ gs) (0 ∷ r) f = scan (exits p n gs) r (λ s → f (stop p k n gs s))
  scan _ _ _ = nothing

  expr-prefix : (e : F.Expr n) (gs : List Goal) (r : W.Words) (f : Stack (E n ∷ gs) → Maybe X) →
    scan (E n ∷ gs) (W.expr e r) f ≡ scan gs r (λ s → f (e , s))
  expr-prefix (F.lit false) gs r f = refl
  expr-prefix (F.lit true) gs r f = refl
  expr-prefix (F.ref v) gs r f = cong (λ o → then? o (λ u → scan gs r (λ s → f (F.ref u , s)))) (W.slot-index v)
  expr-prefix (F.mux c x y) gs r f = expr-prefix c _ _ _ ∙ expr-prefix x _ _ _ ∙ expr-prefix y gs r _

  method-prefix : (m : F.Method n) (gs : List Goal) (r : W.Words) (f : Stack (M n ∷ gs) → Maybe X) →
    scan (M n ∷ gs) (W.method m r) f ≡ scan gs r (λ s → f (m , s))
  method-prefix (F.askM (F.wire d h t) m) gs r f =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t _ _ _ ∙ method-prefix m gs r _
  method-prefix (F.ifM c x y) gs r f = expr-prefix c _ _ _ ∙ method-prefix x _ _ _ ∙ method-prefix y gs r _
  method-prefix (F.deliver a b c) gs r f = expr-prefix a _ _ _ ∙ expr-prefix b _ _ _ ∙ expr-prefix c gs r _

  block-prefix : (b : Block p k n) (gs : List Goal) (r : W.Words) (f : Stack (B p k n ∷ gs) → Maybe X) →
    scan (B p k n ∷ gs) (emit b r) f ≡ scan gs r (λ s → f (b , s))
  block-prefix (S.answer x y) gs r f = expr-prefix x _ _ _ ∙ expr-prefix y gs r _
  block-prefix (S.method m) gs r f = method-prefix m gs r _
  block-prefix {p = client} (S.ask (F.wire d h t) b) gs r f =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t _ _ _ ∙ block-prefix b gs r _
  block-prefix {p = provider} (S.ask (F.wire d h t) b) gs r f =
    expr-prefix d _ _ _ ∙ expr-prefix h _ _ _ ∙ expr-prefix t _ _ _ ∙ block-prefix b gs r _
  block-prefix {p = client} {k} {n} (S.perform v a b) gs r f =
    cong (λ o → then? o λ v' → scan (E n ∷ B client k (two n) ∷ gs) (W.expr a (emit b r))
      (λ { (a' , b' , s) → f (S.perform v' a' b' , s) })) (W.slot-index v) ∙
    expr-prefix a _ _ _ ∙ block-prefix b gs r _
  block-prefix {p = provider} {k} {n} (S.perform v a b) gs r f =
    cong (λ o → then? o λ v' → scan (E n ∷ B provider k (two n) ∷ gs) (W.expr a (emit b r))
      (λ { (a' , b' , s) → f (S.perform v' a' b' , s) })) (W.slot-index v) ∙
    expr-prefix a _ _ _ ∙ block-prefix b gs r _
  block-prefix {p = client} (S.ifB c t u) gs r f = expr-prefix c _ _ _ ∙ block-prefix t _ _ _ ∙ block-prefix u gs r _
  block-prefix {p = provider} (S.ifB c t u) gs r f = expr-prefix c _ _ _ ∙ block-prefix t _ _ _ ∙ block-prefix u gs r _
  block-prefix {p = client} (S.local F.scalar d m t) gs r f = expr-prefix d _ _ _ ∙ block-prefix m _ _ _ ∙ block-prefix t gs r _
  block-prefix {p = provider} (S.local F.scalar d m t) gs r f = expr-prefix d _ _ _ ∙ block-prefix m _ _ _ ∙ block-prefix t gs r _
  block-prefix {p = client} (S.local F.packet d m t) gs r f = expr-prefix d _ _ _ ∙ block-prefix m _ _ _ ∙ block-prefix t gs r _
  block-prefix {p = provider} (S.local F.packet d m t) gs r f = expr-prefix d _ _ _ ∙ block-prefix m _ _ _ ∙ block-prefix t gs r _

  allowed : (b : Bool) → Maybe (b ≡ true)
  allowed true = just refl
  allowed false = nothing

  record Accepted (p : Phase) (k n : ℕ) (ws : W.Words) : Type where
    constructor accepted
    field
      term : Block p k n
      packet : encode term ≡ ws
      runnable : native term ≡ true
  open Accepted

  conform : (ws : W.Words) → Maybe (Block p k n) → Maybe (Accepted p k n ws)
  conform ws nothing = nothing
  conform ws (just b) with discreteList discreteℕ (encode b) ws
  ... | no _ = nothing
  ... | yes q = map-Maybe (accepted b q) (allowed (native b))

module Codec (p : Phase) (k n : ℕ) where
  private
    T = Block p k n

    check : (ws : W.Words) → Maybe (Accepted p k n ws)
    check ws = conform ws (scan (B p k n ∷ []) ws (λ s → just (fst s)))

  decode : W.Words → Maybe T
  decode ws = map-Maybe term (check ws)

  accepts : ∀ ws b → decode ws ≡ just b → (encode b ≡ ws) × (native b ≡ true)
  accepts ws b h with check ws
  ... | nothing = rec (¬nothing≡just h)
  ... | just a = let q = just-inj (term a) b h in
    (cong encode (sym q) ∙ packet a) , (cong native (sym q) ∙ runnable a)

  private
    result : T → Bool → Maybe T
    result b false = nothing
    result b true = just b

    erase-guard : (b : T) (c : Bool) {ws : W.Words}
      (wrap : c ≡ true → Accepted p k n ws) (fixed : ∀ e → term (wrap e) ≡ b) →
      map-Maybe term (map-Maybe wrap (allowed c)) ≡ result b c
    erase-guard b false wrap fixed = refl
    erase-guard b true wrap fixed = cong just (fixed refl)

    own : (b : T) → map-Maybe term (conform (encode b) (just b)) ≡ result b (native b)
    own b with discreteList discreteℕ (encode b) (encode b)
    ... | no deny = rec (deny refl)
    ... | yes q = erase-guard b (native b) (accepted b q) (λ _ → refl)

    emitted : (b : T) → decode (encode b) ≡ result b (native b)
    emitted b = cong (λ o → map-Maybe term (conform (encode b) o)) (block-prefix b [] [] _) ∙ own b

  round : (b : T) → native b ≡ true → decode (encode b) ≡ just b
  round b h = emitted b ∙ cong (result b) h

  rejects-unsupported : (b : T) → native b ≡ false → decode (encode b) ≡ nothing
  rejects-unsupported b h = emitted b ∙ cong (result b) h

  rejects-trailing : (b : T) (w : ℕ) (ws : W.Words) → decode (emit b (w ∷ ws)) ≡ nothing
  rejects-trailing b w ws = cong (λ o → map-Maybe term (conform (emit b (w ∷ ws)) o)) (block-prefix b [] (w ∷ ws) _)

  from-encoding : ∀ ws b → encode b ≡ ws → native b ≡ true → decode ws ≡ just b
  from-encoding ws b packet ok = sym (cong decode packet) ∙ round b ok


provider-cannot-install : ∀ {k n} (s : F.Mode) (d : F.Expr n) (m : Block provider k (two n))
  (t : Block provider (suc k) n) → Codec.decode provider k n (encode (S.local s d m t)) ≡ nothing
provider-cannot-install {k} {n} s d m t = Codec.rejects-unsupported provider k n (S.local s d m t) refl

-- Independently transmitted programs meet at one operation and one value
-- binder. The producer may issue private requests before it offers a method.
module Link (k n : ℕ) where
  import ScopedOperationSource as Lex

  load : W.Words → W.Words → Maybe (Block client k n)
  load producer client-words = then? (W.Producer.decode n producer) λ t →
    map-Maybe (Pub.publish t) (Codec.decode client (suc k) (suc n) client-words)

  loaded : (t : F.Producer n) (c : Block client (suc k) (suc n)) → native c ≡ true →
    load (W.Producer.encode n t) (encode c) ≡ just (Pub.publish t c)
  loaded t c ok =
    cong (λ mt → then? mt (λ u → map-Maybe (Pub.publish u) (Codec.decode client (suc k) (suc n) (encode c))))
      (W.Producer.round n t) ∙ cong (map-Maybe (Pub.publish t)) (Codec.round client (suc k) (suc n) c ok)

  compiled : (γ : S.Scope k) (t : F.Producer n) (c : Block client (suc k) (suc n)) →
    native c ≡ true → (ρ : F.Env n) (w : Bool) →
    map-Maybe (λ b → Lex.compile (S.Written.run γ S.pair b ρ w)) (load (W.Producer.encode n t) (encode c))
      ≡ just (S.Row.P.bind (S.row γ) (Pub.produce γ t ρ w) (Pub.use γ S.pair c ρ))
  compiled γ t c ok ρ w =
    cong (map-Maybe (λ b → Lex.compile (S.Written.run γ S.pair b ρ w))) (loaded t c ok) ∙
    cong just (Pub.compile-publication γ S.pair t c ρ w)

-- Native calls encode (call world, actual argument) separately and answer
-- with the reached world, ticket, and public field, in that wire order.
module Carrier (s : F.Mode) (d u a : Bool) where
  V = O.View (S.op s d) u (A.argument s d u a)

  pack : V → Bool × (Bool × Bool)
  pack v = fst v , snd fields , fst fields
    where fields = S.observe s d u a v

  arrival : (v : V) → O.Operation.next (S.op s d) u (A.argument s d u a) (fst (snd v)) ≡ fst (pack v)
  arrival v = fst (snd (snd v))

visible-field : F.Mode → Bool → Bool → Bool
visible-field F.scalar a badge = badge
visible-field F.packet a badge = a

authored-carrier : ∀ s d u a ticket badge →
  Carrier.pack s d u a (A.target s d a , A.packReply s d u a ticket badge)
  ≡ (A.target s d a , ticket , visible-field s a badge)
authored-carrier F.scalar d u a ticket badge = refl
authored-carrier F.packet d u a ticket badge = refl

module SeparatePackets where
  import AuthoredResidentScopeExample as E
  import ScopedOperationSource as Lex
  import InternalOperationResident as IR
  open IR.Example using (module P)

  private
    v0 : ∀ {n} → F.Expr (suc n)
    v0 = F.ref F.here

    v1 : ∀ {n} → F.Expr (suc (suc n))
    v1 = F.ref (F.there F.here)

    v2 : ∀ {n} → F.Expr (suc (suc (suc n)))
    v2 = F.ref (F.there (F.there F.here))

    closed : F.Env 0
    closed ()

  issued : F.Producer 0
  issued = F.offer F.scalar (F.lit false) (F.lit false) (F.deliver v0 v1 v0)

  consumer : F.Mode → S.Block S.client 1 1
  consumer s = S.ask (F.wire (F.lit true) (F.lit false) (F.lit true))
    (S.local s (F.lit false)
      (S.perform F.here v1 (S.method (F.deliver v0 v1 v2)))
      (S.perform F.here (F.lit false) (S.perform (F.there F.here) v0 (S.answer v2 v1))))

  -- The first client query sets the world to true after publication.
  -- The nested method delegates using that world as its actual argument.
  -- The older method had suggested false and exposes the supplied argument
  -- as its physical tag. The remainder uses independent responses twice.
  dialogue : (s : F.Mode) (w : Bool) →
    Lex.compile (S.Written.run S.root S.pair (Pub.publish issued (consumer s)) closed w)
      ≡ P.call (true , false , true) (λ _ → E.dialogue s true)
  dialogue s w = S.exact S.root S.pair (Pub.publish issued (consumer s)) closed w ∙ remainder s
    where
    remainder : ∀ s → S.Machine.run S.root S.pair (Pub.publish issued (consumer s)) closed w
                       ≡ P.call (true , false , true) (λ _ → E.dialogue s true)
    remainder F.scalar i = P.call (true , false , true) (λ _ → E.machine-dialogue F.scalar true i)
    remainder F.packet i = P.call (true , false , true) (λ _ → E.machine-dialogue F.packet true i)

  open IR.Example using (Wire)

  replay : ∀ {w} → P.Program (S.Output S.pair) w → List Wire × (Bool × S.Fields)
  replay {w} (P.ret fields) = [] , w , fields
  replay (P.call q k) = (q ∷ fst rest) , snd rest
    where rest = replay (k (fst (snd q) , lift (snd (snd q))))

  transcript : (s : F.Mode) (w : Bool) →
    let b = E.exposed s true
    in replay (Lex.compile (S.Written.run S.root S.pair (Pub.publish issued (consumer s)) closed w))
      ≡ (((true , false , true) ∷ (false , true , true) ∷ (false , true , true) ∷
           (false , true , b) ∷ []) , false , b , true)
  transcript F.scalar w = cong replay (dialogue F.scalar w)
  transcript F.packet w = cong replay (dialogue F.packet w)

  issued-words : W.Words
  issued-words = 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []

  consumer-words : F.Mode → W.Words
  consumer-words s = 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ 4 ∷ mode s ∷ 0 ∷ 0 ∷ 2 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷
    2 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 2 ∷ 2 ∷ 0 ∷ 0 ∷ 0 ∷ 2 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 2 ∷ 1 ∷ 1 ∷ []

  issued-encodes : W.Producer.encode 0 issued ≡ issued-words
  issued-encodes = refl

  consumer-encodes : (s : F.Mode) → encode (consumer s) ≡ consumer-words s
  consumer-encodes s = refl

  issued-decodes : W.Producer.decode 0 issued-words ≡ just issued
  issued-decodes = W.Producer.round 0 issued

  consumer-decodes : (s : F.Mode) → Codec.decode client 1 1 (consumer-words s) ≡ just (consumer s)
  consumer-decodes s = Codec.round client 1 1 (consumer s) refl
