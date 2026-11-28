{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxHigherExampleContinuation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt; tt*)
import ConversionSyntaxHigherExampleDomain as D
import ConversionSyntaxOperandsCapture as Operand
open import ConversionSyntaxReflected using (instrument; editor)

module S = D.S
module M = D.M
module Src = D.Src
module VM = Operand.Over.At D.Atom D.Edge ℓ-zero D.ground
module H = VM.H
module P = VM.P

-- The caller supplies a capability that issues a second warrant from
-- the first answer. The resident applies it to its newest lexical slot.
private
  A = S.reply D.now
  caller : S.Key (D.Γ S.▻ A)
  caller = S.at D.now S.drop
  B = S.reply (S.gate caller caller)

issuer = S.piT A B
Γ = D.Γ S.▻ issuer
now : S.Key Γ
now = S.at D.now S.drop
Δ = Γ S.▻ S.reply now

private
  abstract
    cast : ∀ {C a b} → a ≡ b → S.Tm C a → S.Tm C b
    cast {C} = subst (S.Tm C)
    cast-line : ∀ {C a b} (p : a ≡ b) (t : S.Tm C a) → PathP (λ i → S.Tm C (p i)) t (cast p t)
    cast-line {C} = subst-filler (S.Tm C)

  ev : ∀ {C a b} (p : a ≡ b) (t : S.Tm C a) (ρ : M.Env C) →
    PathP (λ i → M.El (p i) ρ) (M.val t ρ) (M.val (cast p t) ρ)
  ev p t ρ i = M.val (cast-line p t i) ρ

  with-policy = S.reply-pull (S.gate D.now D.now) (S.drop {a = issuer})
  with-keys = cong S.reply (S.gate-pull D.now D.now (S.drop {a = issuer}))
  first-permit = cast with-keys (cast with-policy (S.inst D.permit S.drop))

  θ : S.Sub Δ D.Γ
  θ = S.comp S.drop S.drop

  p₁ = S.reply-pull now (S.drop {a = S.reply now})
  p₂ = cong S.reply (S.key-comp D.now (S.drop {a = issuer}) (S.drop {a = S.reply now}))
  p₃ = sym (S.reply-pull D.now θ)
  slot₁ = cast p₁ S.var
  slot₂ = cast p₂ slot₁
  received = cast p₃ slot₂

  f₁ = S.ty-comp issuer (S.drop {a = issuer}) (S.drop {a = S.reply now})
  f₂ = S.pi-pull A B θ
  raw = S.inst S.var (S.drop {a = S.reply now})
  scoped = cast f₁ raw
  issue = cast f₂ scoped
  applied = S.app issue received

  table = S.up θ A
  pass = S.single received
  slots = S.comp table pass
  rebind = S.ty-comp B table pass
  get-grant = S.reply-pull (S.gate caller caller) slots
  get-keys = cong S.reply (S.gate-pull caller caller slots)
  issued₁ = cast rebind applied
  issued₂ = cast get-grant issued₁

route : S.Key Δ
route = S.at caller slots

next-permit : S.Tm Δ (S.reply (S.gate route route))
next-permit = cast get-keys issued₂

permit-observation : (γ : M.Env Γ) (v : D.Ticket (M.val-key now γ)) →
  M.val next-permit (γ , v) ≡ snd γ v
permit-observation γ v =
  sym (ev rebind applied row ∙ ev get-grant issued₁ row ∙ ev get-keys issued₂ row)
  ∙ cong₂ (λ h w → h w) (sym (ev f₁ raw row ∙ ev f₂ scoped row))
        (sym (ev p₁ S.var row ∙ ev p₂ slot₁ row ∙ ev p₃ slot₂ row))
  where row = γ , v

output = S.name (S.names Γ)
resident : Src.Code Γ now output
resident = Src.ask instrument now first-permit route
  (Src.ask editor route next-permit (S.at route S.drop)
    (Src.returnᶜ (S.inst (S.inst (S.inst (S.key S.last) (S.lift-name S.drop)) (S.lift-name S.drop))
                         (S.plug (S.at route S.drop)))))

-- Each recipient owns its issuer. At the expanded cut the very same
-- issuer sends one grant on an inherited answer and the other on a fresh one.
old-row new-row : M.Env Γ
old-row = D.old-row , λ _ → false
new-row = D.new-row , D.classify-tag D.new-cut

offer : ∀ {V : D.World → Type} {w} → P.Program V w → Bool
offer (P.ret _) = false
offer (P.call (D.Run.query _ (q , w , r)) _) = w
offer (P.call (D.Run.travel _ _) _) = false

classifyNext : ∀ {V : D.World → Type} → Σ D.World (P.Program V) → Bool
classifyNext (_ , p) = offer p

module Capture (γ : M.Env Γ) (v : D.Ticket (M.val-key now γ)) where
  program = D.Run.run resident γ
  prefix : H.Trace 1 program
  prefix = v , tt*
  source-next : classifyNext (H.after 1 program prefix) ≡ snd γ v
  source-next = permit-observation γ v

  module Saved = VM.Source resident γ 1 prefix
  image = Saved.image
  resumed = VM.resume image

  -- This observation reads the second wire request without answering it.
  second-request : D.query-head resumed ≡ just (M.val-key now γ , snd γ v)
  second-request = cong D.query-head Saved.at-original-cut
                 ∙ (λ i → just (M.val-key now γ , permit-observation γ v i))

  actual-grant : offer resumed ≡ snd γ v
  actual-grant = cong offer Saved.at-original-cut ∙ permit-observation γ v

  complete : D.Ticket (M.val-key now γ) → P.Play resumed
  complete answer = subst P.Play (sym Saved.at-original-cut) (answer , tt*)

  -- Both the final cut and the returned name coincide, independently of
  -- which warrant the captured code emits and of the second vat's reply.
  final-observation : (r : P.Play resumed) →
    H.readAt resumed r ≡ (M.val-key now γ , M.val-key now γ)
  final-observation r i =
    H.readAt (Saved.at-original-cut i) (subst-filler P.Play Saved.at-original-cut r i)

module Inherited = Capture new-row (inl tt)
module Fresh = Capture new-row (inr tt)

different-futures : Inherited.resumed ≡ Fresh.resumed → ⊥
different-futures p = false≢true
  (sym Inherited.actual-grant ∙ cong offer p ∙ Fresh.actual-grant)

different-images : Inherited.image ≡ Fresh.image → ⊥
different-images p = different-futures (cong VM.resume p)

same-results : (r : P.Play Inherited.resumed) (s : P.Play Fresh.resumed) →
  H.readAt Inherited.resumed r ≡ H.readAt Fresh.resumed s
same-results r s = Inherited.final-observation r ∙ sym (Fresh.final-observation s)

old-only : (v : D.Ticket D.old-cut) → offer (Capture.resumed old-row v) ≡ false
old-only = Capture.actual-grant old-row
