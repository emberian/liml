signature replyProtocolCompareLib =
sig
  datatype verdict =
      Same of Thm.thm
    | Different of {word:Term.term, facts:Term.term, left:Thm.thm, right:Thm.thm,
                    distinction:Thm.thm, shorter:Thm.thm, proof:Thm.thm}
  (* Input: a closed rpd_same G vs p H ws q proposition. Same proves it
     for all input words and finite cuts. Different proves its negation,
     exhibits a concrete word and cut, evaluates both public screens, and
     proves agreement on every shorter word under every cut.
     A residual outside the symbolic arithmetic backend raises HOL_ERR. *)
  val COMPARE : Term.term -> verdict
  (* Conversion result: |- rpd_same ... = T or |- rpd_same ... = F. *)
  val COMPARE_CONV : Abbrev.conv
  val COMPARE_TAC : Abbrev.tactic
end
