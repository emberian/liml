Theory openImageEditor
Ancestors
  imageEditorSearch imageEditor openImage list option pair

(* Every move is an actual pure capsule transaction. The editor may keep
   the current code or submit a replacement, nominate a receiving cut
   (facts and grants), and choose the number of new reads it will fund.
   The receipt is visible even on failure. A refused load leaves the last
   admitted image available for a different experiment. Wrote is a kernel
   verdict; these experiments do not commit a host transaction. *)
Definition oie_refused_def:
  oie_refused OIBad = T /\
  oie_refused (OIEdit n) = T /\
  oie_refused (OIStale n) = T /\
  oie_refused _ = F
End

Definition oie_move_def:
  oie_move entry (code,tape,previous) (proposal,facts,grants,budget) =
    let new = case proposal of NONE => code | SOME revised => revised;
        (out,journal) = oi_run code new entry tape facts grants budget
    in SOME (if oie_refused out then (code,tape,SOME (out,journal))
             else (new,journal,SOME (out,journal)))
End

Definition oie_frame_def:
  oie_frame view (code,tape,previous) = OPTION_MAP view previous
End

Definition oie_begin_def:
  oie_begin code tape = (code,tape,NONE : (oi_out # (num # num # bool) list) option)
End

Theorem oie_receipt_at_cut:
  oi_run code next entry tape facts grants budget = (out,journal) ==>
  ie_view (oie_move entry) (oie_frame view) (code,tape,pr)
    [(SOME next,facts,grants,budget)] = SOME (SOME (view (out,journal)))
Proof
  simp[ie_view_def,oie_move_def,oie_frame_def] >> rw[] >>
  simp[oie_frame_def]
QED

Theorem oie_retry_from_archive:
  oi_run code next entry tape facts grants budget = (out,journal) /\ oie_refused out ==>
  ie_view (oie_move entry) (oie_frame view) (code,tape,pr)
    ((SOME next,facts,grants,budget)::rest) =
  ie_view (oie_move entry) (oie_frame view) (code,tape,SOME (out,journal)) rest
Proof simp[ie_view_def,oie_move_def]
QED

Theorem oie_admit_continuation:
  oi_run code next entry tape facts grants budget = (out,journal) /\ ~oie_refused out ==>
  ie_view (oie_move entry) (oie_frame view) (code,tape,pr)
    ((SOME next,facts,grants,budget)::rest) =
  ie_view (oie_move entry) (oie_frame view) (next,journal,SOME (out,journal)) rest
Proof simp[ie_view_def,oie_move_def]
QED

Definition oie_compare_def:
  oie_compare actions n view entry other left right =
    ies_compare actions n (oie_move entry) (oie_frame view) left
                          (oie_move other) (oie_frame view) right
End

Theorem oie_compare_editors:
  oie_compare actions n view entry other left right = NONE ==>
  (!i obs a j. edit i obs = INR (a,j) ==> MEM a actions) ==>
  ie_client n (oie_move entry) (oie_frame view) edit left c =
  ie_client n (oie_move other) (oie_frame view) edit right c
Proof
  simp[oie_compare_def,ies_compare_exact] >> rpt strip_tac >>
  irule (Q.INST [`allowed` |-> `λa. MEM a actions`] ie_client_ext) >> qexists_tac `actions` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem oie_shortest_playable_probe:
  oie_compare actions n view entry other left right = SOME word ==>
  ie_client (LENGTH word) (oie_move entry) (oie_frame view) ie_probe left word <>
  ie_client (LENGTH word) (oie_move other) (oie_frame view) ie_probe right word /\
  (!m. m < LENGTH word ==> ie_agree m (λa. MEM a actions)
             (oie_move entry) (oie_frame view) left (oie_move other) (oie_frame view) right)
Proof rw[oie_compare_def] >> drule ies_separator_executes >> simp[]
QED
