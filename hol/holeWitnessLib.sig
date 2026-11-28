signature holeWitnessLib =
sig
  datatype verdict =
      Empty of Thm.thm
    | Forced of {word : Term.term, value : Term.term, proof : Thm.thm}
    | Split of {left : Term.term, right : Term.term, proof : Thm.thm}

  (* CLASSIFY (n, allowed, observation) ranges over all natural lists of
     length n. Both functions must be closed, with domain num list.
     Normalization and Presburger decision must cover the applied functions
     and equality of their results. An unsupported decision raises HOL_ERR.
     Empty proves impossibility; Forced proves the exhibited value occurs
     and is universal; Split proves both exhibited words are allowed and
     have different observations. *)
  val CLASSIFY : int * Term.term * Term.term -> verdict
end
