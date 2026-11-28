{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyWireSubject where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
import GenerativeTelescopeContext as C
import GenerativeAnnotation as A
import GenerativeAnnotationCheck as Check
import GenerativeAnnotationQuotation as Q
import GenerativeAnnotatedRequest as Fits
import GenerativeWire as W
open import GenerativeWireScope using (checkUnique)
import GenerativeObservationSource as S
import GenerativeObservationArchive as Archive

-- A method call takes a single paid subject. Its two independent raw terms
-- can include redexes, ascriptions, and references outside the receiving cut.
Packet = W.RawTerm × W.RawTerm
Code : L.Ctx → Type
Code Γ = A.ExprCode Γ L.key × A.ExprCode Γ L.ticket

emit : ∀ {Γ} → Code Γ → Packet
emit (k , t) = W.emitE k , W.emitE t

parse : (Γ : L.Ctx) (w : Packet) → Dec (Σ[ d ∈ Code Γ ] emit d ≡ w)
parse Γ (k , t) with W.decodeE Γ L.key k | W.decodeE Γ L.ticket t
... | no bad | _ = no λ { (d , e) → bad (fst d , cong fst e) }
... | yes _ | no bad = no λ { (d , e) → bad (snd d , cong snd e) }
... | yes (a , p) | yes (b , q) = yes ((a , b) , λ i → p i , q i)

unique : ∀ {Γ} (d e : Code Γ) → emit d ≡ emit e → d ≡ e
unique (k , t) (k′ , t′) h i =
  W.uniqueE {x = k} {y = k′} (cong fst h) i , W.uniqueE {x = t} {y = t′} (cong snd h) i

module At {Γ} (s : G.Tel Γ) where
  Good : Code Γ → Type
  Good (k , t) = Fits.Fits s G.name k × Fits.Fits s (G.reply (A.term k)) t

  check : G.Valid s → (d : Code Γ) → Dec (Good d)
  check V (k , t) with Check.expect V G.nameF k
  ... | no bad = no (λ g → bad (fst g))
  ... | yes kd with Check.expect V (G.replyF (Check.expected V G.nameF k kd)) t
  ...   | no bad = no (λ g → bad (snd g))
  ...   | yes td = yes (kd , td)

  Opening : Packet → Type
  Opening w = Σ[ d ∈ Code Γ ] (emit d ≡ w) × Good d

  receive : G.Valid s → (w : Packet) → Dec (Opening w)
  receive V w = checkUnique w (parse _ w) unique Good (check V)

  reopen : G.Valid s → {w : Packet} → Opening w → S.Operand s
  reopen V ((k , t) , _ , kh , th) =
    S.pay (A.term k) (A.term t) kd (Check.expected V (G.replyF kd) t th)
    where kd = Check.expected V G.nameF k kh

  parsed-equal : {w : Packet} (h j : Opening w) → fst h ≡ fst j
  parsed-equal (d , p , _) (e , q , _) = unique d e (p ∙ sym q)

  normal : {w : Packet} → Opening w → Archive.Input Γ
  normal ((k , t) , _) = Archive.pair (L.nf (A.term k)) (L.nf (A.term t))

  normal-admits : (V : G.Valid s) {w : Packet} (h : Opening w) →
    Archive.At.InputOK s (normal h)
  normal-admits V h = Archive.completeInput V (C.ctx-refl s) V (reopen V h)

  normal-equal : {w : Packet} (h j : Opening w) → normal h ≡ normal j
  normal-equal h j = cong (λ d → Archive.pair (L.nf (A.term (fst d))) (L.nf (A.term (snd d))))
    (parsed-equal h j)

module Written {Γ} {s : G.Tel Γ} (p : S.Operand s) where
  open S.Operand p
  private
    module K = Q.TermImage (Q.quoteE key-typed)
    module T = Q.TermImage (Q.quoteE paid)

  code : Code Γ
  code = K.code , T.code

  packet = emit code

  admits : At.Opening s packet
  admits = code , refl , (K.checked , Eq.eq-path K.principal) ,
    (T.checked , Eq.eq-path (T.principal ∙ cong G.reply (sym K.erases)))

  returned-key : (h : At.Opening s packet) → A.term (fst (fst h)) ≡ key
  returned-key h = cong (λ d → A.term (fst d)) (At.parsed-equal s h admits) ∙ K.erases

  returned-ticket : (h : At.Opening s packet) → A.term (snd (fst h)) ≡ ticket
  returned-ticket h = cong (λ d → A.term (snd d)) (At.parsed-equal s h admits) ∙ T.erases

  archived : (h : At.Opening s packet) → At.normal s h ≡ Archive.quoteInput p
  archived h i = Archive.pair (L.nf (returned-key h i)) (L.nf (returned-ticket h i))
