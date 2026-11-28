Theory fieldJournalExecution
Ancestors fieldJournal replyProtocolExecution replyProtocolService requestMoveExecution
          vatTranslation vatWire list

Definition fj_machine_def:
  fj_machine a p flight fs past extra =
    rp_wire (rp_packet fs extra (rp_archive a past p flight))
End

(* Every newly accepted journal entry corresponds to a fresh application of
   the exported worker; it records exactly the packet words seen at that cut.
   Reopening a previous turn at another cut has a different rule. *)
Theorem fj_worker_transition:
  fj_supply (fj_machine a p flight) resolve stamp facts expected intent
      (FJState xs finished entries) = (after,FJAccepted at words) <=>
  expected = LENGTH xs /\ finished = NONE /\
  ?x. resolve intent = SOME x /\
      AppReturns (LIST_TYPE NUM (32::rp_packet facts [x] (rp_archive a xs p flight)))
                 vat_wire_v (LIST_TYPE NUM words) /\
      fj_success words /\ at = stamp /\
      after = FJState (xs ++ [x]) (if HD words = 9 then SOME (stamp,words) else NONE)
                ((expected,(intent,stamp,words))::entries)
Proof simp[fj_commit_iff,fj_machine_def,translated_reply_words]
QED

Theorem fj_completed_tick:
  fj_supply (fj_machine a p flight) resolve stamp facts expected intent before =
    (after,FJAccepted at (9n::otherWords)) ==>
  fj_tick other now current after = (at,9n::otherWords)
Proof
  Cases_on `before` >> simp[fj_commit_iff] >> rw[] >> simp[fj_tick_def]
QED
