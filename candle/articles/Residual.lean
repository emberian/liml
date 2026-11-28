-- The driver supplies ArticleInputs.lean with the imported theorem and the
-- validated rows of candle/repair-example.json. The argument types and
-- conclusion here independently specify what that imported theorem must say.
import ArticleInputs

theorem fixedSectionResidual (S O F : Type) (u : S) (join : O → F → S)
    (old : S → O) (fresh : S → F) (v : S)
    (reconstruct : (fun h => join (old h) (fresh h)) = fun h => h)
    (carried : old u = old v) : (u = v) = (fresh u = fresh v) :=
  receivedResidual S O F u join old fresh v reconstruct carried

-- Reading a proposition on the two summands gives the universal-quantifier
-- instance. The archived half can be reused for any predicate, on any types.
theorem allCasesIffFresh {L R : Type} (P : L ⊕ R → Prop) (held : ∀ x, P (.inl x)) :
    (∀ x, P x) ↔ ∀ x, P (.inr x) := by
  let full := fun _ : L ⊕ R => True
  let old := fun (h : L ⊕ R → Prop) (x : L) => h (.inl x)
  let fresh := fun (h : L ⊕ R → Prop) (x : R) => h (.inr x)
  have law := fixedSectionResidual _ _ _ P Sum.elim old fresh full
    (by funext h x; cases x <;> rfl) (by funext x; exact eq_true (held x))
  constructor
  · intro h
    have left : P = full := funext fun x => eq_true (h x)
    exact fun x => of_eq_true (congrFun (Eq.mp law left) x)
  · intro h
    have right : fresh P = fresh full := funext fun x => eq_true (h x)
    exact fun x => of_eq_true (congrFun (Eq.mpr law right) x)

namespace Archive

-- The first three words identify a delivery. Matching uses every field of
-- the remaining five-word semantic key, including its immutable root.
def known := statementRows.map (List.drop 3)
def target : Unit ⊕ Unit → List Nat :=
  Sum.elim (fun _ => targetRows[0]!) (fun _ => targetRows[1]!)

theorem allIffMissing (rows : List (List Nat)) (carried : target (.inl ()) ∈ rows) :
    (∀ i, target i ∈ rows) ↔ target (.inr ()) ∈ rows := by
  have law := allCasesIffFresh (fun i => target i ∈ rows) (fun _ => carried)
  exact ⟨fun h => law.mp h (), fun h => law.mpr (fun _ => h)⟩

theorem staleRoot : ¬ ∀ i, target i ∈ known := by
  intro h
  exact (by decide : target (.inr ()) ∉ known) ((allIffMissing known (by decide)).mp h)

theorem repairBy (more : List (List Nat)) :
    (∀ i, target i ∈ known ++ more) ↔ target (.inr ()) ∈ more := by
  have carried : target (.inl ()) ∈ known := by decide
  have absent : target (.inr ()) ∉ known := by decide
  rw [allIffMissing _ (List.mem_append_left _ carried), List.mem_append]
  simp [absent]

example : missingRows = [target (.inr ())] := by decide

theorem supplied : ∀ i, target i ∈ known ++ missingRows :=
  (repairBy missingRows).mpr (by decide)

#print axioms Archive.supplied
end Archive
