signature resTermLib =
sig
  val fuel_measure : Abbrev.hol_type -> Abbrev.term
  val fuel_tac : Abbrev.tactic
  val size_tac : int list -> Abbrev.tactic
end
