Theory vatTurns
Ancestors
  liveVat list option

(* A turn has exactly one opportunity to settle its pending continuation.
   The caller owns the image and the current phase; a received certificate
   does not get to supply either one. *)
Definition try_settle_def:
  try_settle run image rc already_settled =
    if already_settled then NONE else restore run image rc
End

Datatype:
  phase = Waiting | Settled receipt addr
End

Definition advance_def:
  advance run image Waiting rc =
    (case try_settle run image rc F of
       NONE => Waiting
     | SOME reply => Settled rc reply) /\
  advance run image (Settled prior reply) rc = Settled prior reply
End

(* Play an ordered mailbox suffix. This models the serial admission turn
   of one owner. A fork begins a distinct history even when its initial
   phase is copied from this one. *)
Definition deliver_def:
  deliver run image ph [] = ph /\
  deliver run image ph (rc::rs) =
    deliver run image (advance run image ph rc) rs
End

Theorem terminal_absorbs:
  !rs. deliver run image (Settled prior reply) rs = Settled prior reply
Proof
  Induct >> simp[deliver_def, advance_def]
QED

Theorem refused_stays_pending:
  restore run image rc = NONE ==>
  deliver run image Waiting (rc::rs) = deliver run image Waiting rs
Proof
  simp[deliver_def, advance_def, try_settle_def]
QED

Theorem first_accepted_wins:
  restore run image rc = SOME reply ==>
  deliver run image Waiting (rc::rs) = Settled rc reply
Proof
  simp[deliver_def, advance_def, try_settle_def, terminal_absorbs]
QED

(* Independent of which suffix arrives, a settled value came from an
   actually admitted receipt in this mailbox, under this image and run. *)
Theorem settlement_provenance:
  !rs rc reply. deliver run image Waiting rs = Settled rc reply ==>
    MEM rc rs /\ restore run image rc = SOME reply
Proof
  Induct >> simp[deliver_def] >>
  rpt gen_tac >> Cases_on `restore run image h` >>
  simp[advance_def, try_settle_def, terminal_absorbs] >> metis_tac[]
QED
