{-# OPTIONS --cubical --safe --guardedness #-}
module InternalOperationResident where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import PureLambdaSyntax as L
import PureLambdaDenotation as Den
import InternalOperationCode as C
import ScopedOperationFormation as Formation
import ResidentProtocol as RP
import ScopedOperation as O
import ScopedOperationSource as Lex

module Language {ℓ} (W Ticket : Type ℓ) {E : L.Ctx → Type} (basis : C.Basis W Ticket E) where
  module D = Den.Model W Ticket
  module Decode = C.Decode W Ticket basis
  module Row = Lex.Renaming W

  -- A descriptor closes a rank-zero interface over the data actually
  -- available now. Neither a semantic Operation nor a type universe is data.
  record Descriptor : Type ℓ where
    constructor captured
    field
      context : L.Ctx
      code : C.OpCode E context
      environment : D.Env context

  operation : Descriptor → O.Operation W
  operation (captured Γ c γ) = Decode.operation c γ
  module Op (d : Descriptor) = O.Operation (operation d)

  -- First-class drivers carry the checked method's primitive request tree.
  -- The input type varies with both the selected descriptor and the call cut.
  record Driver (R : Row.Row) (w : W) : Type ℓ where
    constructor driver
    field
      descriptor : Descriptor
      method : O.One.Method (Row.sig R) (operation descriptor)
      argument : Op.Arg descriptor w
  open Driver

  Receipt : W → Type ℓ
  Receipt z = Σ[ d ∈ Descriptor ] Σ[ w ∈ W ] Σ[ a ∈ Op.Arg d w ] O.atEnd (operation d) w a z

  Flag = Lift {j = ℓ} Bool
  pick : ∀ {A : Type ℓ} → Flag → A → A → A
  pick (lift true) t f = t
  pick (lift false) t f = f

  empty-environment : D.Env L.∅
  empty-environment ()

  -- Values carry their denotations as indices. Function-valued environment
  -- variables are typed imports. Constructing an interface uses rank-zero
  -- code and an explicit substitution of its free variables.
  data Value : (G : Type ℓ) (A : G → Type ℓ) → ((g : G) → A g) → Type (ℓ-suc ℓ) where
    top : ∀ {G : Type ℓ} {A : G → Type ℓ} → Value (Σ G A) (λ g → A (fst g)) snd
    wk : ∀ {G} {A B : G → Type ℓ} {v} → Value G A v → Value (Σ G B) (λ g → A (fst g)) (λ g → v (fst g))
    key : ∀ {G} (k : W) → Value G (λ _ → W) (λ _ → k)
    ticket : ∀ {G} (t : Ticket) → Value G (λ _ → Ticket) (λ _ → t)
    unit : ∀ {G} → Value G (λ _ → Unit*) (λ _ → tt*)
    bit : ∀ {G} (b : Bool) → Value G (λ _ → Flag) (λ _ → lift b)
    to-flag : ∀ {G} {A : G → Type ℓ} {v} → Value G A v →
      Value G (λ g → Lift {j = ℓ} (A g)) (λ g → lift (v g))
    from-flag : ∀ {G} {A : G → Type ℓ} {v} → Value G (λ g → Lift {j = ℓ} (A g)) v →
      Value G A (λ g → lower (v g))
    same : ∀ {G A u} → Value G A u → Value G (λ g → u g ≡ u g) (λ _ → refl)
    apply : ∀ {G} {A : G → Type ℓ} {B : (g : G) → A g → Type ℓ} {f x} →
      Value G (λ g → (a : A g) → B g a) f → Value G A x → Value G (λ g → B g (x g)) (λ g → f g (x g))
    pair : ∀ {G} {A : G → Type ℓ} {B : (g : G) → A g → Type ℓ} {u v} →
      Value G A u → Value G (λ g → B g (u g)) v → Value G (λ g → Σ (A g) (B g)) (λ g → u g , v g)
    first : ∀ {G} {A : G → Type ℓ} {B : (g : G) → A g → Type ℓ} {p} →
      Value G (λ g → Σ (A g) (B g)) p → Value G A (λ g → fst (p g))
    second : ∀ {G} {A : G → Type ℓ} {B : (g : G) → A g → Type ℓ} {p} →
      Value G (λ g → Σ (A g) (B g)) p → Value G (λ g → B g (fst (p g))) (λ g → snd (p g))
    select : ∀ {G A b u v} → Value G (λ _ → Flag) b → Value G A u → Value G A v →
      Value G A (λ g → pick (b g) (u g) (v g))
    ambient : ∀ {G} {A B : G → Type ℓ} {u} → Value G A u → Value G (λ g → A g ⊎ B g) (λ g → inl (u g))
    fresh : ∀ {G} {A B : G → Type ℓ} {u} → Value G B u → Value G (λ g → A g ⊎ B g) (λ g → inr (u g))
    arg : ∀ {G} {R : G → Row.Row} {w : G → W} {p} → Value G (λ g → Driver (R g) (w g)) p →
      Value G (λ g → Op.Arg (descriptor (p g)) (w g)) (λ g → argument (p g))
    raw : ∀ {G Γ} (c : C.OpCode E Γ) → Value G (λ _ → Lift {j = ℓ} (C.OpCode E Γ)) (λ _ → lift c)
    form : ∀ {G Γ a} (f : C.Family L.Term Γ a) →
      Value G (λ _ → Lift {j = ℓ} (C.Family L.Term Γ a)) (λ _ → lift f)
    term : ∀ {G Γ a} (t : L.Term Γ a) → Value G (λ _ → Lift {j = ℓ} (L.Term Γ a)) (λ _ → lift t)
    law : ∀ {G Γ} (q : C.Law L.Term E Γ) → Value G (λ _ → Lift {j = ℓ} (C.Law L.Term E Γ)) (λ _ → lift q)
    both : ∀ {G Γ q r} → Value G (λ _ → Lift {j = ℓ} (C.Law L.Term E Γ)) q →
      Value G (λ _ → Lift {j = ℓ} (C.Law L.Term E Γ)) r →
      Value G (λ _ → Lift {j = ℓ} (C.Law L.Term E Γ)) (λ g → lift (C.both (lower (q g)) (lower (r g))))
    describe : ∀ {G Γ a b argT replyT dest policy} →
      Value G (λ _ → Lift {j = ℓ} (C.Family L.Term (Γ L.▻ L.key) a)) argT →
      Value G (λ _ → Lift {j = ℓ} (C.Family L.Term (Γ L.▻ L.key L.▻ a) b)) replyT →
      Value G (λ _ → Lift {j = ℓ} (L.Term (Γ L.▻ L.key L.▻ a L.▻ b) L.key)) dest →
      Value G (λ _ → Lift {j = ℓ} (C.Law L.Term E (Γ L.▻ L.key L.▻ a L.▻ b L.▻ L.key))) policy →
      Value G (λ _ → Lift {j = ℓ} (C.OpCode E Γ))
        (λ g → lift (C.desc (lower (argT g)) (lower (replyT g)) (lower (dest g)) (lower (policy g))))
    empty-env : ∀ {G} → Value G (λ _ → D.Env L.∅) (λ _ → empty-environment)
    extend-env : ∀ {G Γ a ρ v} → Value G (λ _ → D.Env Γ) ρ → Value G (λ _ → D.Val a) v →
      Value G (λ _ → D.Env (Γ L.▻ a)) (λ g → D.extend (ρ g) (v g))
    capture : ∀ {G Γ c ρ} → Value G (λ _ → Lift {j = ℓ} (C.OpCode E Γ)) c → Value G (λ _ → D.Env Γ) ρ →
      Value G (λ _ → Descriptor) (λ g → captured Γ (lower (c g)) (ρ g))

  -- A dynamic call returns at the method's actual world. Its client initially
  -- runs at the declared successor, so it carries the dependent packet back
  -- along the received clock; closing the declaration transports it forward.
  module Call (R : Row.Row) where
    module P = RP.Protocol (Row.sig R)

    invoke : ∀ {w} → Driver R w → Lex.Source (Row.sig R) Receipt w
    invoke {w} (driver d m a) = Lex.declare (operation d) (λ z x → Lex.from-program (m z x))
      (Lex.ask (inr a) λ { (z , r , p , h) → Lex.pure (subst Receipt (sym p) (d , w , a , r , p , h)) })

    private
      unmove : ∀ {u z} (p : u ≡ z) (v : Receipt z) →
        P.move p (P.ret (subst Receipt (sym p) v)) ≡ P.ret v
      unmove {u} p = J (λ z q → (v : Receipt z) → P.move q (P.ret (subst Receipt (sym q) v)) ≡ P.ret v)
        (λ v → substRefl {B = P.Program Receipt} (P.ret (subst Receipt refl v)) ∙
               cong P.ret (substRefl {B = Receipt} v)) p

    delivers : ∀ {w} (v : Driver R w) → Lex.compile (invoke v) ≡
      P.bind (method v w (argument v)) (λ z rr → P.ret (descriptor v , w , argument v , rr))
    delivers {w} (driver d m a) =
      cong (λ t → P.bind t _) (Lex.compile-program (m w a)) ∙
      cong (P.bind (m w a)) (funExt λ z → funExt λ rr → unmove (fst (snd rr)) (d , w , a , rr))

  MethodInputs : ∀ {G : Type ℓ} → (G → Descriptor) → Type ℓ
  MethodInputs {G} d = Σ[ g ∈ G ] Σ[ u ∈ W ] Op.Arg (d g) u

  -- The row and world may change in a binder. Each procedure's input and
  -- result family are calculated from its selected code at the captured
  -- environment, including when that code came from a previous request.
  data Body : (G : Type ℓ) → (G → Row.Row) → (G → W) → (G → W → Type ℓ) → Type (ℓ-suc ℓ) where
    yield : ∀ {G R w A v} → Value G (λ g → A g (w g)) v → Body G R w A
    branch : ∀ {G R w A b} → Value G (λ _ → Flag) b → Body G R w A → Body G R w A → Body G R w A
    ask : ∀ {G R w A c} → Value G (λ g → Row.Row.Cmd (R g) (w g)) c →
      Body (Σ[ g ∈ G ] Row.Row.Ans (R g) (w g) (c g)) (λ s → R (fst s))
        (λ { (g , r) → Row.Row.dest (R g) (w g) (c g) r }) (λ s → A (fst s)) → Body G R w A
    consume : ∀ {G R w A B} → Body G R w B →
      Body (Σ[ g ∈ G ] Σ W (B g)) (λ s → R (fst s)) (λ s → fst (snd s)) (λ s → A (fst s)) → Body G R w A
    offer : ∀ {G R w d a} → Value G (λ _ → Descriptor) d →
      Body (MethodInputs d) (λ s → R (fst s)) (λ s → fst (snd s))
        (λ { (g , u , x) → O.atEnd (operation (d g)) u x }) →
      Value G (λ g → Op.Arg (d g) (w g)) a → Body G R w (λ g z → Driver (R g) z)
    install : ∀ {G R w A p} → Value G (λ g → Driver (R g) (w g)) p →
      Body G (λ g → Row.ext (R g) (operation (descriptor (p g)))) w A → Body G R w A
    call : ∀ {G R w p} → Value G (λ g → Driver (R g) (w g)) p → Body G R w (λ _ → Receipt)

  run : ∀ {G R w A} → Body G R w A → (g : G) → Lex.Source (Row.sig (R g)) (A g) (w g)
  run (yield {v = v} _) g = Lex.pure (v g)
  run (branch {b = b} _ t f) g with lower (b g)
  ... | true = run t g
  ... | false = run f g
  run (ask {c = c} _ k) g = Lex.ask (c g) (λ r → run k (g , r))
  run (consume b k) g = Lex.bind (run b g) (λ z v → run k (g , z , v))
  run (offer {d = d} {a = a} _ m _) g = Lex.pure (driver (d g) (λ z x → Lex.compile (run m (g , z , x))) (a g))
  run (install {p = p} _ t) g = Lex.declare (operation (descriptor (p g)))
    (λ z x → Lex.from-program (method (p g) z x)) (run t g)
  run {R = R} (call {p = p} _) g = Call.invoke (R g) (p g)

  -- One caller serves any producer, even when different runs have
  -- different input and reply arities, or return their drivers at different cuts.
  dispatch : ∀ {G R w} → Body G R w (λ g z → Driver (R g) z) → Body G R w (λ _ → Receipt)
  dispatch producer = consume producer (call (second top))

  dispatch-exact : ∀ {G R w} (producer : Body G R w (λ g z → Driver (R g) z)) (g : G) →
    Lex.compile (run (dispatch producer) g) ≡ RP.Protocol.bind (Row.sig (R g)) (Lex.compile (run producer g))
      (λ z v → RP.Protocol.bind (Row.sig (R g)) (method v z (argument v))
        (λ end rr → RP.Protocol.ret (descriptor v , z , argument v , rr)))
  dispatch-exact {R = R} producer g = Lex.compile-bind (run producer g) (λ z v → Call.invoke (R g) v) ∙
    cong (RP.Protocol.bind (Row.sig (R g)) (Lex.compile (run producer g)))
         (funExt λ z → funExt λ v → Call.delivers (R g) v)

-- A closed resident exercises construction, capture, effectful method choice
-- and dynamic invocation without any function-valued inputs.
module Example where
  open import Cubical.Data.Bool using (false≢true)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Sigma.Base using (_×_)
  open import Cubical.Data.Unit.Base using (Unit; tt)

  -- A wire names the receiving cut, distinguishes acquisition from a method
  -- request, and gives the method's tag. Acquisition can return either key
  -- while the initial world stays false.
  Wire = Bool × (Bool × Bool)
  Answer = Bool × Lift {j = ℓ-zero} Bool

  acquire : Wire
  acquire = false , false , false

  query : Bool → Bool → Wire
  query tag key = key , true , tag

  S : RP.Signature ℓ-zero ℓ-zero ℓ-zero
  RP.Signature.World S = Bool
  RP.Signature.Command S w = Wire
  RP.Signature.Answer S w c = Answer
  RP.Signature.next S w c v = fst c
  module P = RP.Protocol S

  methods-distinct : ∀ k k′ → query false k ≡ query true k′ → ⊥
  methods-distinct k k′ p = false≢true (cong (λ wire → snd (snd wire)) p)

  E : L.Ctx → Type
  E _ = ⊥

  basis : C.Basis Bool Bool E
  C.Basis.Answers basis _ _ = Unit
  C.Basis.Trace basis n w z = w ≡ z
  C.Basis.route basis n x y p = p
  C.Basis.read-law basis ()

  module M = Language Bool Bool basis
  R = Lex.row S

  private
    Γ = L.∅ L.▻ L.key

  -- Three binders separate the captured key from the descriptor's successor.
  -- The return contract records arrival at that key and an orientation badge.
  policy : Bool → C.Law L.Term E (Γ L.▻ L.key L.▻ L.ticket L.▻ L.ticket L.▻ L.key)
  policy true = C.both (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz)))))) (C.badge C.origin)
  policy false = C.both (C.badge C.origin) (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz))))))

  spec : Bool → C.OpCode E Γ
  spec tag = C.desc C.scalar C.scalar (L.var (L.vs (L.vs (L.vs L.vz)))) (policy tag)

  G = Unit × Answer
  key : G → Bool
  key g = fst (snd g)

  -- These helpers only fix the dependent pair indices for ordinary products.
  V : (G A : Type) → (G → A) → Type₁
  V G A v = M.Value G (λ _ → A) v

  both : ∀ {G A B x y} → V G A x → V G B y → V G (A × B) (λ g → x g , y g)
  both {A = A} {B} = M.pair {A = λ _ → A} {B = λ _ _ → B}

  left : ∀ {G A B v} → V G (A × B) v → V G A (λ g → fst (v g))
  left {A = A} {B} = M.first {A = λ _ → A} {B = λ _ _ → B}

  right : ∀ {G A B v} → V G (A × B) v → V G B (λ g → snd (v g))
  right {A = A} {B} = M.second {A = λ _ → A} {B = λ _ _ → B}

  key-source : V G Bool key
  key-source = left M.top

  captured-key : Bool → Bool → M.Descriptor
  captured-key tag v = M.captured Γ (spec tag) (M.D.extend M.empty-environment v)

  policy-source : (tag : Bool) → V G _ (λ _ → lift (policy tag))
  policy-source true = M.both
    (M.law (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz))))))) (M.law (C.badge C.origin))
  policy-source false = M.both (M.law (C.badge C.origin))
    (M.law (C.equal (L.var L.vz) (L.var (L.vs (L.vs (L.vs (L.vs L.vz)))))))

  descriptor : (tag : Bool) → V G M.Descriptor (λ g → captured-key tag (key g))
  descriptor tag = M.capture (M.describe (M.form C.scalar) (M.form C.scalar)
    (M.term (C.Shape.successor (spec tag))) (policy-source tag))
    (M.extend-env {a = L.key} M.empty-env key-source)

  Inputs After : Bool → Type
  Inputs tag = M.MethodInputs (λ (g : G) → captured-key tag (key g))
  After tag = Inputs tag × Answer

  method : (tag : Bool) → M.Body (Inputs tag) (λ _ → R) (λ s → fst (snd s))
    (λ { (g , u , a) → O.atEnd (M.operation (captured-key tag (key g))) u a })
  method tag = M.ask (both (M.wk key-source) (both (M.key true) (M.key tag)))
    (M.yield (M.pair (both (left M.top) M.unit) (M.pair (M.same (saved {tag})) (evidence tag))))
    where
    saved : ∀ {b} → V (After b) Bool (λ x → key (fst (fst x)))
    saved = M.wk (M.wk key-source)

    witness : (b : Bool) (r : After b) → O.Operation.Law (M.operation (captured-key b (key (fst (fst r)))))
      (fst (snd (fst r))) (snd (snd (fst r))) (fst (snd r) , tt*) (key (fst (fst r))) refl
    witness true r = refl , snd (snd r)
    witness false r = snd (snd r) , refl

    evidence : (b : Bool) → M.Value (After b) _ (witness b)
    evidence true = M.pair (M.same (saved {true})) (right M.top)
    evidence false = M.pair (right M.top) (M.same (saved {false}))

  selected : M.Body G (λ _ → R) (λ _ → false) (λ _ z → M.Driver R z)
  selected = M.branch (right M.top)
    (M.offer (descriptor true) (method true) (both (M.ticket false) M.unit))
    (M.offer (descriptor false) (method false) (both (M.ticket false) M.unit))

  flow : M.Body Unit (λ _ → R) (λ _ → false) (λ _ → M.Receipt)
  flow = M.ask (both (M.key false) (both (M.key false) (M.key false)))
         (M.consume selected (M.call (M.second M.top)))

  result : (chosen tag : Bool) (reply : Answer) → M.Receipt chosen
  result chosen true (ticket , badge) = captured-key true chosen , false , (false , tt*) ,
    (ticket , tt*) , refl , refl , badge
  result chosen false (ticket , badge) = captured-key false chosen , false , (false , tt*) ,
    (ticket , tt*) , refl , badge , refl

  -- The second command and the entire returned packet can be inspected in
  -- the primitive protocol, for every possible pair of environment answers.
  dialogue : P.Program M.Receipt false
  dialogue = P.call acquire λ { (chosen , lift tag) →
    P.call (query tag chosen) (λ reply → P.ret (result chosen tag reply)) }

  private
    chosen-driver : (chosen tag : Bool) → M.Driver R false
    chosen-driver chosen tag = M.driver (captured-key tag chosen)
      (λ z x → Lex.compile (M.run (method tag) ((tt , chosen , lift tag) , z , x))) (false , tt*)

    branch-exact : (chosen tag : Bool) →
      Lex.compile (M.run (M.consume selected (M.call (M.second M.top))) (tt , chosen , lift tag)) ≡
      P.call (query tag chosen) (λ reply → P.ret (result chosen tag reply))
    branch-exact chosen true = M.Call.delivers R (chosen-driver chosen true)
    branch-exact chosen false = M.Call.delivers R (chosen-driver chosen false)

  flow-exact : Lex.compile (M.run flow tt) ≡ dialogue
  flow-exact i = P.call acquire (λ { (chosen , lift tag) → branch-exact chosen tag i })

-- Re-enter the earlier displayed source presentation with checked formation
-- proofs. Looking at an arity tree alone cannot infer these proofs for
-- arbitrary imported keys. When supplied, both routes decode the same
-- operation, including the generated law at its actual endpoint.
module Displayed {ℓ} (S : RP.Signature ℓ ℓ ℓ) (Ticket : Type ℓ) {E}
  (B : C.Basis (RP.Signature.World S) Ticket E) where
  module P = RP.Protocol S
  W = P.World
  module Old = Formation.Author S Ticket (C.Basis.Answers B)
  module Y = Old.Lang
  module I = Y.I
  module R = C.Decode W Ticket B

  family : ∀ {Γ a} (Ω : I.Context Γ) → C.Family L.Term Γ a → I.Family Ω a
  family Ω A w = R.family A (I.env Ω w)

  module At {Γ} (c : C.OpCode E Γ) (δ : R.D.Env Γ) where
    private module K = C.Shape c
    Ω : I.Context (Γ L.▻ L.key)
    Ω = I.context W (R.D.extend δ)

    argument = family Ω K.argument
    Inputs = I.extend Ω argument
    reply = family Inputs K.response
    Replies = I.extend Inputs reply
    destination : I.Typed {Ω = Replies} (Y.Name Replies)
    destination = K.successor , λ _ → tt*

    record Formed : Type (ℓ-suc ℓ) where
      field
        input : Y.Form Ω argument
        output : Y.Form Inputs reply
        next : Y.Expr Replies (Y.Name Replies) destination

    module Derivation (typed : Formed) where
      interface : Old.Interface Ω
      Old.Interface.input interface = K.input
      Old.Interface.output interface = K.output
      Old.Interface.Arg interface = argument
      Old.Interface.form-arg interface = Formed.input typed
      Old.Interface.Reply interface = reply
      Old.Interface.form-reply interface = Formed.output typed
      Old.Interface.destination interface = destination
      Old.Interface.form-destination interface = Formed.next typed
      module As = Old.Telescope (λ w → w) interface

      contract : As.Contract As.start
      contract w (x , _) (r , _) z p = R.law K.contract
        (R.D.extend (R.D.extend (R.D.extend (R.D.extend δ w) x) r) z) _ z p

      agrees : As.operation As.start contract ≡ R.operation c δ
      agrees = refl

  -- An open code whose answer is itself a dependent pair. The successor
  -- uses the first projection of an unknown reply, and the law demands
  -- evidence for its second field at the reached world.
  selected : ∀ {Γ} → C.OpCode E Γ
  selected = C.desc C.name (C.sigma C.name (C.reply (L.var L.vz))) (L.firstT (L.var L.vz))
    (C.ground (L.var L.vz) (L.secondT (L.var (L.vs L.vz))))

  module Selected {Γ} (δ : R.D.Env Γ) where
    module F = At selected δ
    module Packet = Y.Signature F.Inputs
    module Here = Y.Signature F.Replies

    formed : F.Formed
    F.Formed.input formed = Y.name
    F.Formed.output formed = Packet.packet
    F.Formed.next formed = Y.first {A = Y.Name F.Replies} {B = Here.AtKey}
      Y.name (Y.top {Ω = F.Inputs} Packet.packet)

    module Judged = F.Derivation formed

    issued-at : (w k : W) (a : R.D.Val L.key) (ticket : Ticket)
      (h : C.Basis.Answers B k ticket) (z : W) (p : k ≡ z) →
      O.Operation.Law (R.operation selected δ) w (a , tt*) ((k , ticket) , tt* , h) z p
        ≡ C.Basis.Answers B z ticket
    issued-at w k a t h z p = refl

-- The same external command can now return drivers with different input
-- and reply types. Both are consumed by the same source-level call site.
module Heterogeneous where
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Bool using (false≢true; not)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  open Example using (module M; module P; R; S; E; basis; G; Answer; Wire; acquire; query; V; both; left; right;
                      key; key-source; captured-key; descriptor; method; result)
  private
    Γ = L.∅ L.▻ L.key

    -- The key and ticket are separate fields. The fresh operation moves
    -- to the key actually returned and certifies arrival there.
    packet-shape : C.OpCode E Γ
    packet-shape = C.desc C.name (C.sigma C.name C.scalar) (L.firstT (L.var L.vz))
      (C.equal (L.var L.vz) (L.firstT (L.var (L.vs L.vz))))

  packet : Bool → M.Descriptor
  packet k = M.captured Γ packet-shape (M.D.extend M.empty-environment k)

  packet-code : V G M.Descriptor (λ g → packet (key g))
  packet-code = M.capture (M.raw packet-shape) (M.extend-env {a = L.key} M.empty-env key-source)

  private
    PacketInputs = M.MethodInputs (λ (g : G) → packet (key g))
    packet-method : M.Body PacketInputs (λ _ → R) (λ s → fst (snd s))
      (λ { (g , w , a) → O.atEnd (M.operation (packet (key g))) w a })
    packet-method = M.ask (both (left (right M.top)) (both (M.key true) (M.key true)))
      (M.yield (M.pair (both (both saved (left M.top)) (both M.unit M.unit))
                       (M.pair (M.same saved) (M.same saved))))
      where
      saved : V _ Bool (λ (s : Σ PacketInputs (λ _ → Answer)) → fst (snd (snd (fst s))))
      saved = M.wk (left (right M.top))

  offered : M.Body G (λ _ → R) (λ _ → false) (λ _ z → M.Driver R z)
  offered = M.branch (right M.top)
    (M.offer packet-code packet-method (both key-source M.unit))
    (M.offer (descriptor false) (method false) (both (M.ticket false) M.unit))

  flow : M.Body Unit (λ _ → R) (λ _ → false) (λ _ → M.Receipt)
  flow = M.ask (both (M.key false) (both (M.key false) (M.key false))) (M.dispatch offered)

  packet-result : (chosen : Bool) → Answer → M.Receipt chosen
  packet-result chosen (t , _) = packet chosen , false , (chosen , tt*) ,
    ((chosen , t) , tt* , tt*) , refl , refl

  returned : (chosen mode : Bool) → Answer → M.Receipt chosen
  returned chosen true = packet-result chosen
  returned chosen false = result chosen false

  dialogue : P.Program M.Receipt false
  dialogue = P.call acquire λ { (chosen , lift mode) →
    P.call (query mode chosen) (λ reply → P.ret (returned chosen mode reply)) }

  private
    dispatch-at : (chosen mode : Bool) →
      Lex.compile (M.run (M.dispatch offered) (tt , chosen , lift mode)) ≡
      P.call (query mode chosen) (λ reply → P.ret (returned chosen mode reply))
    dispatch-at chosen true = M.dispatch-exact offered (tt , chosen , lift true)
    dispatch-at chosen false = M.dispatch-exact offered (tt , chosen , lift false)

  flow-exact : Lex.compile (M.run flow tt) ≡ dialogue
  flow-exact i = P.call acquire (λ { (chosen , lift mode) → dispatch-at chosen mode i })

  -- Reading the reply arity from the actual receipt distinguishes the two
  -- runs even when their reached world and the wire's second reply agree.
  private
    product? : L.Ty → Bool
    product? (a L.⊗ b) = true
    product? _ = false

  packet-reply? : ∀ {z} → M.Receipt z → Bool
  packet-reply? r = product? (C.Shape.output (M.Descriptor.code (fst r)))

  results-distinct : (chosen : Bool) (reply : Answer) → returned chosen false reply ≡ returned chosen true reply → ⊥
  results-distinct chosen reply p = false≢true (cong packet-reply? p)

  -- At a fixed ingress key and call cut no scalar encoding can cover all
  -- packet replies. Diagonalize against its two possible scalar inputs.
  reply-types-distinct : (chosen : Bool) →
    M.Op.Reply (captured-key false chosen) false (false , tt*) ≃
    M.Op.Reply (packet chosen) false (chosen , tt*) → ⊥
  reply-types-distinct chosen e = misses (invEq e missing) (secEq e missing)
    where
    Scalar = M.Op.Reply (captured-key false chosen) false (false , tt*)
    Packet = M.Op.Reply (packet chosen) false (chosen , tt*)
    f = fst e
    missing : Packet
    missing = (not (fst (fst (f (false , tt*)))) , not (snd (fst (f (true , tt*))))) , tt* , tt*

    changed : (b : Bool) → b ≡ not b → ⊥
    changed false = false≢true
    changed true p = false≢true (sym p)

    misses : (s : Scalar) → f s ≡ missing → ⊥
    misses (false , tt*) p = changed _ (cong (λ r → fst (fst r)) p)
    misses (true , tt*) p = changed _ (cong (λ r → snd (fst r)) p)
