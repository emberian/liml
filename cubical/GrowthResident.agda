{-# OPTIONS --cubical --safe --guardedness #-}
module GrowthResident where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import ResidentLanguage
import FiberGrowth

-- Object source with a typed link environment. The environment contains
-- query names, the next-query constructor, a warrant, and the eliminator.
-- The replies themselves must arrive through two separate source demands.
module Source {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  module M = ResidentLanguage.Machine X F (λ x _ → x)
  open M

  private
    weaken : ∀ {G A t} {B : Fam G} → Tm G A t
           → Tm (Σ G B) (λ u → A (fst u)) (λ u → t (fst u))
    weaken t = inst t wk

  Names = Σ Two (λ _ → X)
  start fresh done : Names → X
  start z = old₂ (fst z)
  fresh z = new₂ (fst z)
  done = snd

  startT : Tm Names (λ _ → X) start
  startT = weaken oldTerm
  freshT : Tm Names (λ _ → X) fresh
  freshT = weaken top
  doneT : Tm Names (λ _ → X) done
  doneT = top

  namesCon : Con Names
  namesCon = extend (extend (extend empty name) name) name

  Selector : Fam Names
  Selector z = F (fresh z) → X
  selectorTy : Ty Names Selector
  selectorTy = piT (evidence freshT) name

  Selectors = Σ Names Selector
  Tickets = Σ Selectors (λ v → F (start (fst v)))
  ticketTy : Ty Selectors (λ v → F (start (fst v)))
  ticketTy = evidence (weaken startT)

  early : Tickets → X
  early g = fresh (fst (fst g))
  late : Tickets → X
  late g = done (fst (fst g))
  seamKey : (g : Tickets) → F (early g) → X
  seamKey g = snd (fst g)
  First = Σ Tickets (λ g → F (early g))

  seamKeyT : Tm First (λ _ → X) (λ z → seamKey (fst z) (snd z))
  seamKeyT = app {B = λ _ → X} (weaken (weaken top)) top

  Fold : Fam Tickets
  Fold g = (freshCase : F (early g)) → F (seamKey g freshCase) → F (late g)

  foldTy : Ty Tickets Fold
  foldTy = piT (evidence (weaken (weaken freshT)))
               (piT (evidence seamKeyT) (evidence (weaken (weaken (weaken (weaken doneT))))))

  Frame = Σ Tickets Fold
  frameCon : Con Frame
  frameCon = extend (extend (extend namesCon selectorTy) ticketTy) foldTy

  begin : Frame → X
  begin g = start (fst (fst (fst g)))
  beginT : Tm Frame (λ _ → X) begin
  beginT = weaken (weaken (weaken startT))

  firstQuery : Tm Frame (λ _ → X) (λ g → early (fst g))
  firstQuery = weaken (weaken (weaken freshT))

  credential : Tm Frame (λ g → F (begin g)) (λ g → snd (fst g))
  credential = weaken top

  OneReply = Σ Frame (λ g → F (early (fst g)))
  secondName : OneReply → X
  secondName (g , a) = seamKey (fst g) a
  secondQuery : Tm OneReply (λ _ → X) secondName
  secondQuery = app {B = λ _ → X} (weaken (weaken (weaken top))) top

  Both = Σ OneReply (λ v → F (secondName v))
  finishAt : Both → X
  finishAt ((g , a) , h) = late (fst g)
  finishAtT : Tm Both (λ _ → X) finishAt
  finishAtT = weaken (weaken (weaken (weaken (weaken doneT))))

  -- The continuation computes with the first response twice. Once it
  -- selects the second query; next it applies the eliminator at that very
  -- branch, so the type expected of the seam proof matches the second reply.
  partialFold : Tm OneReply
    (λ v → F (secondName v) → F (late (fst (fst v))))
    (λ v → snd (fst v) (snd v))
  partialFold = app {B = λ { (v , a) → F (seamKey (fst (fst v)) a) → F (late (fst (fst v))) }}
                    (weaken top) top

  useReplies : Tm Both (λ h → F (finishAt h))
    (λ h → snd (fst (fst h)) (snd (fst h)) (snd h))
  useReplies = app {B = λ z → F (finishAt (fst z))} (weaken partialFold) top

  image : Image frameCon F
  image = archive begin beginT (evidence top)
    (demand firstQuery credential (weaken beginT)
      (demand secondQuery (weaken credential) finishAtT (finish useReplies)))

  link : (x a z : X) (k : F a → X) (w : F x)
       → ((v : F a) → F (k v) → F z) → Frame
  link x a z k w f = ((((((tt* , x) , a) , z) , k) , w) , f)

-- Specialize the *same* open source for any pushout at this level.
-- The linked eliminator is the constructive HIT eliminator of this chart.
module Growth {ℓ : Level} {Old New Rim : Type ℓ}
              (left : Rim → Old) (right : Rim → New)
              (E : Pushout left right → Type ℓ) (s : (x : Old) → E (inl x)) where
  module G = FiberGrowth.Growth left right E
  data Name : Type ℓ where
    warrant new finished : Name
    seam : G.Added → Name

  Evidence : Name → Type ℓ
  Evidence warrant = Unit*
  Evidence new = G.Added
  Evidence (seam fresh) = (z : Rim) → PathP (λ i → E (push z i)) (s (left z)) (fresh (right z))
  Evidence finished = fiber G.restrict s

  module S = Source Name Evidence
  module M = S.M

  frame : S.Frame
  frame = S.link warrant new finished seam tt* λ fresh h → G.extend s (fresh , h) , refl

  image = S.image
  Run = M.Run (M.body image) frame
  receipt : G.Residual s → Run
  receipt (a , h) = a , h , tt*

  residual : Run → G.Residual s
  residual (a , h , _) = a , h

  replies-exact : Run ≃ G.Residual s
  replies-exact = isoToEquiv (iso residual receipt (λ _ → refl) λ { (a , h , tt*) → refl })

  checked : (r : Run) → fiber G.restrict s
  checked r = M.result (M.body image) frame r

  -- Recover both replies from any extension. Agreement with the *given*
  -- saved section is itself data, so reindex the seam witnesses along it.
  replay : fiber G.restrict s → Run
  replay (section , p) = receipt (subst G.Residual p (G.recover section))

  replay-checked : (r : Run) → replay (checked r) ≡ r
  replay-checked (a , h , tt*) = cong receipt (substRefl {B = G.Residual} {x = s} (a , h))

  checked-replay : (v : fiber G.restrict s) → checked (replay v) ≡ v
  checked-replay (section , p) = sym (rebuild ∙ follow)
    where
    rebuild : Path (fiber G.restrict s) (section , p) (G.extend (G.restrict section) (G.recover section) , p)
    rebuild i = G.reconstruct section (~ i) , p
    follow : Path (fiber G.restrict s) (G.extend (G.restrict section) (G.recover section) , p) (checked (replay (section , p)))
    follow i = G.extend (p i) (subst-filler G.Residual p (G.recover section) i) , (λ j → p (i ∨ j))

  -- Its forward map is literally the result of evaluating this source body.
  extensions-exact : Run ≃ fiber G.restrict s
  extensions-exact = isoToEquiv (iso checked replay checked-replay replay-checked)

  source-old-β : (r : Run) (x : Old) → checked r .fst (inl x) ≡ s x
  source-old-β r x = refl
  source-new-β : (r : Run) (y : New) → checked r .fst (inr y) ≡ fst r y
  source-new-β r y = refl
  source-seam-β : (r : Run) (z : Rim) → (λ i → checked r .fst (push z i)) ≡ snd r .fst z
  source-seam-β r z = refl

module Twisted (s : FiberGrowth.Twisted.G.Saved) where
  open FiberGrowth.Twisted using (pt; Options; no-residual)
  module G = Growth pt pt Options s

  -- Every Boolean branch selection answers the first request. The second
  -- asks for compatibility with both seams; its type is empty in every branch.
  no-second-reply : (a : G.Evidence G.new) → G.Evidence (G.seam a) → ⊥
  no-second-reply a h = no-residual s (a , h)

  no-run : G.Run → ⊥
  no-run r = no-residual s (G.residual r)

  no-interpreter-play : G.M.P.Play (G.M.denote (G.M.body G.image) G.frame) → ⊥
  no-interpreter-play r = no-run (G.M.decode (G.M.body G.image) G.frame r)
