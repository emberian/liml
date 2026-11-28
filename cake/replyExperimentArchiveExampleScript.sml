Theory replyExperimentArchiveExample
Ancestors replyExperimentMachineUniversal replyExperimentMachine framedAdaptive
  fieldCheckpointMergeExample framedFutureExample replyProtocolService
  replyExperimentSymbolicExample replyExperimentWord

(* The caller supplies two byte archives and receiving cuts. The lexical
   types, historical input, clock and receipt are recovered from each flight. *)
local
  open replyExperimentArchiveLib
  fun checkpoint flight cut =
    {archive= ``rp_archive 203 [47] ffx_schema ^flight``,cut=cut}
  val earlier = checkpoint ``ffx_flight 2 [T;F]`` ``ffx_cut``
  val later = checkpoint ``ffx_flight 3 [F;T]`` ``ffx_cut``
in
  val _ = case COMPARE earlier later of
      Different {separation,left_replay,right_replay,...} =>
        (ignore (save_thm ("rea_clock_separates",separation));
         ignore (save_thm ("rea_clock_left_tape",left_replay));
         ignore (save_thm ("rea_clock_right_tape",right_replay)))
    | _ => raise Fail "the received clock should distinguish these response programs"
  val _ = case COMPARE earlier earlier of
      Same {policies,...} => ignore (save_thm ("rea_all_clients",policies))
    | _ => raise Fail "self-comparison should cover every adaptive numerical client"
  val _ = case COMPARE earlier (checkpoint ``ffx_flight 3 [F;T]`` ``ffx_revoked``) of
      Unavailable {right_read,...} => ignore (save_thm ("rea_revoked_archive",right_read))
    | _ => raise Fail "the second receiver cannot re-admit this flight"
end
