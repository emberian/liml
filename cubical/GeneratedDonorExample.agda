{-# OPTIONS --cubical --safe --guardedness #-}
module GeneratedDonorExample where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (⊥)
import ResidentGrowthRepair
import ResidentLanguage
import ReflectedEcho
import ReflectedRelationBase
import ReflectedProgram
import ReflectedCalculus
import SourceEquations
import GrowingExecutions

-- A local read originally returns its cached bit immediately. A newly
-- attached chart has one cached overlap and one branch requiring another
-- vat read. Two complete runs at that fresh branch can return different bits.
Slots : Unit → Type₀
Slots _ = Lift {j = ℓ-zero} Bool
gate : Unit → Unit → Unit
gate x _ = x
module M = ResidentLanguage.Machine Unit Slots gate
  using (extend; empty; name; Tm; top; falseT; inst; wk; finish; signature; module P)
module L = SourceEquations.Laws Unit Slots gate using (Request; request)
module H = ReflectedProgram.Hosting Unit _≡_ Unit Slots gate (λ x → x) (λ _ _ p → p) using (close; meaning)
module S = ReflectedCalculus.Syntax Unit _≡_
  using (Cmd; Key; Tm; Ty; at; atom; done; drop; empty; gate; gate-pull; last; last-plug; plug; reply; reply-pull; var; _▻_)
module Model = ReflectedCalculus.Syntax.Model Unit _≡_ Unit Slots gate (λ x → x) (λ _ _ p → p) using (val; Env; El)

Local = M.extend M.empty M.name
local : Unit* {ℓ-zero} × Unit → Unit
local = snd
key : M.Tm _ (λ _ → Unit) local
key = M.top
lookup : L.Request {Γ = Local} {x = local} {A = Slots}
lookup = L.request key M.falseT (M.inst key M.wk) (M.finish M.top)

left : Unit → Slots tt
left _ = lift false
right : Unit → Bool
right _ = false
module G = ResidentGrowthRepair.At.Repair Unit Slots gate lookup (tt* , tt) left right
  using (Clauses; Run; replay; branch)

-- These are commands in the generated syntax. The cached bit and the
-- warrant are lexical declarations in the donor's lower environment.
origin : S.Key S.empty
origin = S.atom tt
Γ = S.empty S.▻ S.reply (S.gate origin origin)
clock : S.Key Γ
clock = S.at origin S.drop
stored : S.Key Γ
stored = S.at (S.gate origin origin) S.drop
env : Bool → Model.Env Γ
env b = tt* , lift b

private
  abstract
    cast : ∀ {a b : S.Ty Γ} → a ≡ b → S.Tm Γ a → S.Tm Γ b
    cast = subst (S.Tm Γ)
    cast-path : ∀ {a b : S.Ty Γ} (p : a ≡ b) (t : S.Tm Γ a) →
                PathP (λ i → S.Tm Γ (p i)) t (cast p t)
    cast-path = subst-filler (S.Tm Γ)

  project = S.reply-pull (S.gate origin origin) (S.drop {a = S.reply (S.gate origin origin)})
  at-key = sym (cong S.reply (S.last-plug stored))
  at-reply = sym (S.reply-pull S.last (S.plug stored))
  ticket = cast project S.var
  ticket-at-key = cast at-key ticket
  cache = cast at-reply ticket-at-key

  permit : S.Tm Γ (S.reply (S.gate clock clock))
  permit = cast (cong S.reply (S.gate-pull origin origin S.drop)) ticket

module Echo = ReflectedEcho.Over.Resident Unit _≡_ clock clock permit using (echo)
module Ground = ReflectedRelationBase.Over Unit _≡_ using (Ground; module Ground)
model : Ground.Ground ℓ-zero
Ground.Ground.World model = Unit
Ground.Ground.Ticket model = Slots
Ground.Ground.policy model = gate
Ground.Ground.point model x = x
Ground.Ground.edge model _ _ p = p

module Heard = ReflectedEcho.Over.Resident.At Unit _≡_ clock clock permit model (env false)
  using (value-is-answer)

cached : S.Cmd Γ stored (S.reply S.last)
cached = S.done cache
remote = Echo.echo

donor : G.Clauses (λ _ → tt)
donor false = H.close cached (env false)
donor true = H.close remote (env false)

cache-value : lift false ≡ Model.val cache (env false)
cache-value = step project S.var ∙ step at-key ticket ∙ step at-reply ticket-at-key
  where
  step : ∀ {a b : S.Ty Γ} (p : a ≡ b) (v : S.Tm Γ a) →
         PathP (λ i → Model.El (p i) (env false))
               (Model.val v (env false)) (Model.val (cast p v) (env false))
  step p v i = Model.val (cast-path p v i) (env false)

cache-sound : M.P.ret (lift false) ≡ H.meaning (donor false)
cache-sound = cong M.P.ret cache-value

receipt : G.Run
receipt = G.replay ((λ _ → tt) , donor , (λ _ → refl) , (λ _ → cache-sound))

module Executed = GrowingExecutions.Runs M.signature
  {A = Slots} left right (G.branch receipt) using (Execution; readback)
cached-execution : (v : Slots tt) → Executed.Execution
cached-execution v = inl v , tt*
cached-value : (v : Slots tt) → Executed.readback (cached-execution v) ≡ (tt , v)
cached-value _ = refl

remote-execution : (b : Slots tt) → Executed.Execution
remote-execution b = inr true , b , tt*

remote-value : (b : Slots tt) → Executed.readback (remote-execution b) ≡ (tt , b)
remote-value b = cong (λ v → tt , v) (Heard.value-is-answer (b , tt*))

-- The four upper answers are identical in both runs. A subsequent answer
-- to the installed lower command decides their observable result.
different-results : Executed.readback (remote-execution (lift true)) ≡
                    Executed.readback (remote-execution (lift false)) →
                    ⊥
different-results same = true≢false
  (cong (λ z → lower (snd z)) (sym (remote-value (lift true)) ∙ same ∙ remote-value (lift false)))

-- A different upper dialogue can legitimately donate the cached closure
-- for both fresh replies. Its old chart and seam are the same. On the very
-- same off-rim reply, its continuation cannot produce the remote outcome.
cached-receipt : G.Run
cached-receipt = G.replay ((λ _ → tt) , (λ _ → donor false) , (λ _ → refl) , (λ _ → cache-sound))

MayReturnTrue : G.Run → Type₀
MayReturnTrue r = M.P.Diamond p (λ run → lower (M.P.value p run) ≡ true)
  where p = G.branch r (inr true) .snd

can-return-true : MayReturnTrue receipt
can-return-true = (lift true , tt*) , cong lower (Heard.value-is-answer (lift true , tt*))

cache-cannot-return-true : MayReturnTrue cached-receipt → ⊥
cache-cannot-return-true (_ , claims-true) = true≢false (sym claims-true ∙ sym (cong lower cache-value))

distinct-repairs : receipt ≡ cached-receipt → ⊥
distinct-repairs p = cache-cannot-return-true (subst MayReturnTrue p can-return-true)
