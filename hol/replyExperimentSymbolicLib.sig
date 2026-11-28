signature replyExperimentSymbolicLib =
sig
  datatype verdict =
      Same of Thm.thm
    | Different of {word:Term.term, tape:Term.term, tape_proof:Thm.thm,
                    left:Thm.thm, right:Thm.thm,
                    distinction:Thm.thm, proof:Thm.thm}

  (* Classify a closed comparison of two pinned sources:
       rac_same (rpa_pin G vs p past) (xs,fs) (rpa_pin H ws q other) (ys,gs).
     Each send ranges over every natural. The bound counts further sends on
     the shallower side and comes from the two concrete pins. Each side has
     its own cut; the quantification includes arbitrary common donations.

     Same certifies equality of all traces. Different returns a concrete word
     of the computed arity, the actual (possibly shorter) separating tape,
     and kernel theorems for producing the tape, both traces, their
     inequality, and the negation of the given comparison.

     The supported fragment is determined by normalization: on a list of
     fresh numerical variables at the computed arity, the word test and the
     classifier's quantified queries must reduce to closed Presburger
     formulas. This includes affine tests involving several sends. Opaque
     operations, unsupported arithmetic, and normalization failure raise a
     HOL error and yield neither verdict. *)
  val COMPARE : Term.term -> verdict
  val COMPARE_CONV : Abbrev.conv
  val COMPARE_TAC : Abbrev.tactic
end
