Theory fieldCheckpointDescent
Ancestors fieldCheckpointReach fieldCheckpointImage dependentCoordinatePredicates
          fieldRegraftOrigin fieldRegraftService fieldRegraftWords list

(* Each source is an actual 36 input. The roster states which branches the
   observer promises to cover. Compare observations after successful open
   transports, so malformed, blocked, and already finished runs contribute
   no fabricated checkpoint. *)
Theorem fcp_descends_iff:
  (?Q. fci_descends (fcp_slice roster see) P Q) <=>
  !x y a b i j c d k l fs gs.
    roster x /\ roster y /\ fcp_edge x a i c k fs /\ fcp_edge y b j d l gs /\
    see a i c = see b j d ==> (P x <=> P y)
Proof
  simp[fcp_slice_def,fcp_view_def,fci_descends_def] >>
  eq_tac >- metis_tac[] >>
  strip_tac >>
  qexists_tac `\v. ?x. roster x /\ fcp_view see x v /\ P x` >>
  simp[fcp_view_def] >> metis_tac[]
QED

(* Every grounded next reply accepted on this cut. Equality of these sets
   is exactly the condition under which every fixed answer can be checked
   from the destination observation alone. *)
Theorem fcp_transfer_all_iff:
  (!w. ?Q. fci_descends (fcp_slice roster see) (\x. fcp_can x w) Q) <=>
  !x y a b i j c d k l fs gs.
    roster x /\ roster y /\ fcp_edge x a i c k fs /\ fcp_edge y b j d l gs /\
    see a i c = see b j d ==>
    !w. fcp_advance fs k w <=> fcp_advance gs l w
Proof
  simp[fcp_descends_iff] >> metis_tac[fcp_can_exact]
QED

Definition fcp_common_def:
  fcp_common roster see v w <=>
    fci_positive (fcp_slice roster see) (\raw. fcp_can raw w) v
End

Theorem fcp_common_exact:
  fcp_common roster see v w <=>
    fci_image (fcp_slice roster see) v /\
    !x a i c k fs. roster x /\ fcp_edge x a i c k fs /\ see a i c = v ==>
                  fcp_advance fs k w
Proof
  simp[fcp_common_def,fci_positive_def,fci_must_def,fcp_slice_def,fcp_view_def] >>
  metis_tac[fcp_can_exact]
QED

(* A new source reaching an already inhabited view reduces its permissible
   replies by intersection with the newcomer. No existing proof at the old
   cut grants the new cut permission to consume that answer. *)
Theorem fcp_common_grows:
  fci_image (fcp_slice old see) v ==>
  (fcp_common (\x. old x \/ born x) see v w <=>
   fcp_common old see v w /\
   !x a i c k fs. born x /\ fcp_edge x a i c k fs /\ see a i c = v ==>
                   fcp_advance fs k w)
Proof
  simp[fcp_common_exact,fci_image_def,fcp_slice_def] >> metis_tac[]
QED

Theorem fcp_two_admissions:
  fcp_edge x a i c k fs /\ fcp_edge y b j d l gs /\
  see a i c = v /\ see b j d = v ==>
  (fcp_common (\r. r=x \/ r=y) see v w <=>
   fcp_advance fs k w /\ fcp_advance gs l w)
Proof
  simp[fcp_common_def,fci_positive_def,fci_image_def,fci_must_def,fcp_slice_def] >>
  metis_tac[fcp_view_exact,fcp_can_exact]
QED

Theorem fcp_local_without_common:
  fcp_edge x a i c k fs /\ fcp_edge y b j d l gs /\
  see a i c = v /\ see b j d = v /\
  (?w. fcp_advance fs k w) /\ (?w. fcp_advance gs l w) /\
  (!w. ~(fcp_advance fs k w /\ fcp_advance gs l w)) ==>
  fci_positive (fcp_slice (\r. r=x \/ r=y) see) (\r. ?w. fcp_can r w) v /\
  ~?w. fcp_common (\r. r=x \/ r=y) see v w
Proof
  strip_tac >> conj_tac
  >- (simp[fci_positive_def,fci_image_def,fci_must_def,fcp_slice_def] >>
      metis_tac[fcp_view_exact,fcp_can_exact]) >>
  metis_tac[fcp_two_admissions]
QED

(* The same guarded universal interpretation specializes to the admitted
   coordinate charts used for 34 and 35. An empty view forces no receipt. *)
Theorem fcp_chart_positive:
  fci_positive (\x qs. dcz_from ctx dom cs x qs) P qs <=>
  dc_chart_ok dom cs qs /\ dcz_forces ctx dom cs qs P
Proof
  Cases_on `dc_candidates ctx dom cs qs` >>
  simp[fci_positive_def,fci_image_def,fci_must_def,dcz_from_def,dcz_forces_def,EVERY_MEM] >>
  metis_tac[]
QED

(* Index checkpoints by their actual waiting packets alone. Multiple
   custodians may reach the same packet with different evidence. *)
Definition fcp_projects_def:
  fcp_projects roster old out <=>
    ?raw moved archive live. roster raw /\ fcp_edge raw old moved out archive live
End

Definition fcp_anchor_def:
  fcp_anchor (8n::1n::key::src::dst::clock::warrant::pushed::pulled::reply::ret::rest) =
    SOME [key;src;warrant;pulled] /\
  fcp_anchor _ = NONE
End

Triviality fcp_success_tail:
  LENGTH (xs:num list)::(xs++a) = LENGTH ys::(ys++b) <=> xs=ys /\ a=b
Proof simp[] >> metis_tac[APPEND_11_LENGTH]
QED

Theorem fcp_anchor_preserved:
  fcp_edge raw old moved out archive live ==>
  ?key src warrant pulled.
    fcp_anchor old = SOME [key;src;warrant;pulled] /\
    fcp_anchor out = SOME [key;src;warrant;pulled]
Proof
  simp[fcp_edge_def] >> strip_tac >> gvs[frg_wire_def,frg_wire_with_def] >>
  qpat_x_assum `frg_serve _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o REWRITE_RULE[frg_success_def]) >>
  disch_then (strip_assume_tac o MATCH_MP frg_both_worker_outputs) >>
  fs[Once fcp_success_tail,LET_THM] >> gvs[fcp_anchor_def]
QED

(* Arbitrary predicates on key, source port, source warrant and pulled-back
   reply descend on every reachable target, for every admitted roster.
   The result depends on the two receipts and their shared physical origin. *)
Theorem fcp_anchor_predicates:
  fci_descends (fcp_projects roster) (\old. P (fcp_anchor old)) (\out. P (fcp_anchor out))
Proof simp[fci_descends_def,fcp_projects_def] >> metis_tac[fcp_anchor_preserved]
QED

Theorem fcp_projects_iff:
  (?Q. fci_descends (fcp_projects roster) P Q) <=>
  !x y raw raw' i j out a b fs gs.
    roster raw /\ roster raw' /\ fcp_edge raw x i out a fs /\ fcp_edge raw' y j out b gs ==>
    (P x <=> P y)
Proof
  eq_tac >- (simp[fci_descends_def,fcp_projects_def] >> metis_tac[]) >>
  strip_tac >> qexists_tac `fci_may (fcp_projects roster) P` >>
  simp[fci_descends_may,fci_uniform_def,fcp_projects_def] >> metis_tac[]
QED
