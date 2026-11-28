signature holeResidentLib =
sig
  datatype verdict =
      Inconsistent of Thm.thm
    | Uniform of {witness : Term.term, observation : Term.term, proof : Thm.thm}
    | Ambiguous of {left : Term.term, right : Term.term, proof : Thm.thm}
  (* program is a closed expression of type hp_tree, typically
     hp_compile context environment code slots, optionally specialized with
     hr_fill. All arity many natural parameters range over the supplied
     permit predicate. channel takes the parameter word and packed
     descriptor; hpo_admitted cut performs the recipient's evidence check.
     The stage theorem identifies the original expression with its reusable
     tree, and the verdict proves a fact about the original expression.
     Unsupported arithmetic propagates HOL_ERR. *)
  val RUN : {arity : int, program : Term.term, permit : Term.term, channel : Term.term}
    -> {residual : Term.term, stage : Thm.thm, verdict : verdict}
end
