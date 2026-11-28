signature replyExperimentArchiveLib =
sig
  type endpoint = {archive : Term.term, cut : Term.term}
  datatype comparison =
      Unavailable of {left_read : Thm.thm, right_read : Thm.thm}
    | Same of {policies : Thm.thm, source : Thm.thm}
    | Different of {word : Term.term, tape : Term.term, separation : Thm.thm,
                    left_replay : Thm.thm, right_replay : Thm.thm, source : Thm.thm}

  (* Compare two closed opcode-32 archive word lists at the receivers' own
     cuts. Same covers every finite client, every natural-valued send and
     every shared donation, including clients reacting to earlier screens.
     On Different, each replay theorem names the exact archive and complete
     list of public screens. The theorem interprets these via AppReturns.
     An unresolved symbolic arithmetic query raises HOL_ERR. *)
  val COMPARE : endpoint -> endpoint -> comparison
end
