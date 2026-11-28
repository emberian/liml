Theory clockProofChartSparseScan
Ancestors arithmetic list

(* After two consecutive ordinary inputs, the first possible break of
   agreement is an exception. Include the two successors to cover a
   disagreement immediately after an exceptional input. *)
Definition cps_offsets_def:
  cps_offsets [] = [] /\
  cps_offsets (n::ns) = n::SUC n::SUC (SUC n)::cps_offsets ns
End

Definition cps_candidates_def:
  cps_candidates ns = 1::2::cps_offsets ns
End

(* Zero means that no positive candidate satisfies P. Candidate order and
   duplicates can be arbitrary. *)
Definition cps_scan_def:
  cps_scan P [] = 0 /\
  cps_scan P (x::xs) =
    let y = cps_scan P xs in
      if 0 < x /\ P x /\ (y = 0 \/ x < y) then x else y
End
