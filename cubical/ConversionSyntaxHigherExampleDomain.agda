{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherExampleDomain where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionSyntaxReflected
import ReflectedCommandRelations
import ReflectedEcho
import ReflectedRelationBase

Atom = Unit
Edge : Atom → Atom → Type
Edge _ _ = Unit
module O = ReflectedRelationBase.Over Atom Edge
module S = O.S
module Src = ConversionSyntaxReflected.Source Atom Edge

-- The first bit selects a recipient. The second selects its request or
-- authority fiber. The new recipient accepts a second kind of reply.
World = Bool × Bool
old-cut new-cut : World
old-cut = false , false
new-cut = true , false

Ticket : World → Type
Ticket (p , true) = Bool
Ticket (false , false) = Unit
Ticket (true , false) = Unit ⊎ Unit

policy : World → World → World
policy x q = fst x , true

ground : O.Ground ℓ-zero
ground = record { World = World ; Ticket = Ticket ; policy = policy
                ; point = λ _ → old-cut ; edge = λ _ _ _ → refl }
module M = O.Sem ground
module Run = Src.Run ground

-- The queried key is the lexical current cut. The last slot carries an
-- actual warrant issued under that cut's policy.
base = S.names S.empty
current : S.Key base
current = S.last
grant = S.reply (S.gate current current)
Γ = base S.▻ grant
now : S.Key Γ
now = S.at current S.drop

private
  abstract
    cast : ∀ {a b} → a ≡ b → S.Tm Γ a → S.Tm Γ b
    cast = subst (S.Tm Γ)
    cast-line : ∀ {a b} (p : a ≡ b) (t : S.Tm Γ a) → PathP (λ i → S.Tm Γ (p i)) t (cast p t)
    cast-line = subst-filler (S.Tm Γ)

  pull-grant = S.reply-pull (S.gate current current) (S.drop {a = grant})
  distribute = cong S.reply (S.gate-pull current current (S.drop {a = grant}))

permit : S.Tm Γ (S.reply (S.gate now now))
permit = cast distribute (cast pull-grant S.var)

permit-value : (γ : M.Env Γ) → M.val permit γ ≡ snd γ
permit-value γ = sym ((λ i → M.val (cast-line pull-grant S.var i) γ)
                    ∙ (λ i → M.val (cast-line distribute (cast pull-grant S.var) i) γ))

module Echo = ReflectedEcho.Over.Resident Atom Edge now now permit
resident : Src.Code Γ now Echo.output
resident = Src.old Echo.echo

old-row new-row : M.Env Γ
old-row = (tt* , old-cut) , false
new-row = (tt* , new-cut) , true

-- Read the request actually sent by the source machine, with its
-- destination key and authority. A trip across a clock sends no query.
query-head : ∀ {A : World → Type} {x} → Run.L.P.Program A x → Maybe (World × Bool)
query-head (Run.L.P.ret _) = nothing
query-head (Run.L.P.call (Run.query tag (q , w , route)) _) = just (q , w)
query-head (Run.L.P.call (Run.travel _ _) _) = nothing

old-program = Run.run resident old-row
new-program = Run.run resident new-row

old-head : query-head old-program ≡ just (old-cut , false)
old-head i = just (old-cut , permit-value old-row i)
new-head : query-head new-program ≡ just (new-cut , true)
new-head i = just (new-cut , permit-value new-row i)

-- A change of recipient can preserve the request while changing both
-- its authority and its reply fiber. Every old warrant and old answer
-- has exactly one image under this chart.
data Change : World → World → Type where
  stay : (w : World) → Change w w
  grow : (k : Bool) → Change (false , k) (true , k)

transfer : ∀ {x y} → Change x y → Ticket x → Ticket y
transfer (stay _) v = v
transfer (grow true) = not
transfer (grow false) = inl

policy-change : ∀ {x y q r} → Change x y → Change q r → Change (policy x q) (policy y r)
policy-change (stay x) _ = stay (fst x , true)
policy-change (grow _) _ = grow true

chart : O.GroundRel ground ground ℓ-zero
chart = record { WorldR = Change ; TicketR = λ c u v → transfer c u ≡ v
               ; policyR = policy-change ; pointR = λ _ → stay old-cut ; edgeR = λ _ _ _ → refl }

total-forward : ∀ {x y} (c : Change x y) (v : Ticket x) →
                isContr (Σ[ v′ ∈ Ticket y ] transfer c v ≡ v′)
total-forward c v = isContrSingl (transfer c v)

module Related = ReflectedCommandRelations.Interpret.For Atom Edge ground ground chart
rows-related : Related.Core.envR Γ old-row new-row
rows-related = (tt* , grow false) , refl

live-warrant : transfer (grow true) (M.val permit old-row) ≡ M.val permit new-row
live-warrant = Related.Core.Val permit old-row new-row rows-related

warrants-differ : M.val permit old-row ≡ M.val permit new-row → ⊥
warrants-differ h = false≢true (sym (permit-value old-row) ∙ h ∙ permit-value new-row)

-- The same chart works for every reflected command in this lexical
-- context, including nested calls that select their next cut by reply.
module Every {x a} (c : S.Cmd Γ x a) where
  module T = Related.Trace a {old-row} {new-row} rows-related
  simulation = Related.executeR c {old-row} {new-row} rows-related

  all-old-runs : (ρ : M.P.Play (M.execute c old-row)) → isContr (T.RightLifts simulation ρ)
  all-old-runs = T.unique-right (λ o v → total-forward (fst o) v) simulation

old-result→new : Ticket old-cut → Ticket new-cut
old-result→new = transfer (grow false)
fresh : Ticket new-cut
fresh = inr tt

-- This observation can be applied before or after changing recipients.
-- It reads the grant bit in authority fibers and distinguishes the new
-- reply constructor in a request fiber.
classify-tag : (w : World) → Ticket w → Bool
classify-tag (p , true) v = v
classify-tag (false , false) _ = false
classify-tag (true , false) (inl _) = false
classify-tag (true , false) (inr _) = true

old-run : Run.L.P.Play old-program
old-run = tt , tt*

all-old-tags : (ρ : Run.L.P.Play old-program) →
  classify-tag old-cut (Run.L.P.value old-program ρ) ≡ false
all-old-tags ρ = refl

private
  module Old = Echo.At ground old-row
  module New = Echo.At ground new-row

replay : Run.L.P.Play old-program → Run.L.P.Play new-program
replay ρ = old-result→new (fst ρ) , tt*

replay-output : (ρ : Run.L.P.Play old-program) →
  old-result→new (Run.L.P.value old-program ρ) ≡ Run.L.P.value new-program (replay ρ)
replay-output ρ = cong old-result→new (Old.value-is-answer ρ) ∙ sym (New.value-is-answer (replay ρ))

fresh-run : Run.L.P.Play new-program
fresh-run = fresh , tt*

fresh-output : Run.L.P.value new-program fresh-run ≡ fresh
fresh-output = New.value-is-answer fresh-run

fresh-has-no-source : (ρ : Run.L.P.Play old-program) →
  old-result→new (Run.L.P.value old-program ρ) ≡ Run.L.P.value new-program fresh-run → ⊥
fresh-has-no-source ρ h = false≢true (cong (classify-tag new-cut) (h ∙ fresh-output))

fresh-tag : classify-tag new-cut (Run.L.P.value new-program fresh-run) ≡ true
fresh-tag = cong (classify-tag new-cut) fresh-output
