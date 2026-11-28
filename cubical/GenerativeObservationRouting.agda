{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationRouting where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationDispatch

-- The two destinations have genuinely different receipt types, even
-- though they serialize precisely the same raw ticket. Only the left
-- destination supplies a bit that can be used for a guarded read.
Answer : Bool → Type
Answer false = Bool
Answer true = Unit

data Method : Type where read-bit : Method
module M = GenerativeObservationDispatch.Model Method Bool Unit (λ k _ → Answer k)
module W = M.W
module D = M.D

-- An ordinary method table is installed at the receiver; a second
-- installation below revokes the same name. Neither changes the frame.
table : M.Installation
M.Installation.CanRead table _ _ _ _ _ = Unit
M.Installation.observe table _ _ false _ b _ = b
M.Installation.observe table _ _ true _ _ _ = false

module Live = M.Installed table

left-key = G.snoc G.root G.name
left = G.snoc left-key (G.reply (L.var L.vz))
right-key = G.snoc left G.name
cut = G.snoc right-key (G.reply (L.var L.vz))

Γ = L.∅ L.▻ L.key L.▻ L.ticket L.▻ L.key L.▻ L.ticket
lk rk : L.Var Γ L.key
lp : L.Var Γ L.ticket
lk = L.vs (L.vs (L.vs L.vz))
lp = L.vs (L.vs L.vz)
rk = L.vs L.vz

request : S.Operand cut
request = S.pay (L.var lk) (L.var lp) (G.var lk) (G.var lp)

next = G.snoc cut (G.reply (S.Operand.key request))

incoming back onward : S.Operand next
incoming = S.pay (L.var (L.vs lk)) (L.var L.vz) (G.var (L.vs lk)) (G.var L.vz)
back = S.pay (L.var (L.vs lk)) (L.var (L.vs lp)) (G.var (L.vs lk)) (G.var (L.vs lp))
onward = S.pay (L.var (L.vs rk)) (L.var (L.vs L.vz)) (G.var (L.vs rk)) (G.var (L.vs L.vz))

frame : S.Frame Method cut
frame = S.ask request (S.inspect read-bit incoming (S.send onward) (S.send back))

ρ : D.Env Γ
ρ = D.extend (D.extend (D.extend (D.extend (W.B.I.env (W.B.worlds G.root) tt*) false) tt) true) tt

origin : W.WEnv cut ρ
origin L.vz = tt
origin (L.vs L.vz) = tt*
origin (L.vs (L.vs L.vz)) = false
origin (L.vs (L.vs (L.vs L.vz))) = tt*
origin (L.vs (L.vs (L.vs (L.vs ()))))

live = Live.start frame ρ origin false

-- The incoming ticket token is tt in both runs. Only its warrant changes.
play : Bool → Live.P.Play live
play false = (tt , false) , tt , tt*
play true  = (tt , true) , tt , tt*

returned : Bool → M.Paid
returned b = Live.P.value live (play b)

left-result : returned false ≡ (false , tt , false)
left-result = refl

right-result : returned true ≡ (true , tt , tt)
right-result = refl

separates : fst (returned false) ≡ fst (returned true) → ⊥
separates q = false≢true (sym (cong fst left-result) ∙ q ∙ cong fst right-result)

revoked : M.Installation
M.Installation.CanRead revoked _ _ _ _ _ = ⊥
M.Installation.observe revoked _ _ _ _ _ ()

module Off = M.Installed revoked
blocked : Off.P.Play (Off.start frame ρ origin false) → ⊥
blocked p = fst (snd p)

-- Every destination in the original request grammar receives precisely
-- this same arity environment on both arrivals. Even a different source
-- expression at that arity cannot implement the installed router.
outside-pure : (t : L.Term (Γ L.▻ L.ticket) L.key) →
  ((b : Bool) → D.eval t (D.extend ρ tt) ≡ fst (returned b)) → ⊥
outside-pure t matches = separates (sym (matches false) ∙ matches true)
