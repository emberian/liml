Theory replyChartCover
Ancestors replyExperimentChart holeFutureCertificate replyProtocolObservation holeDonation
          residentCalculus requestTransport list arithmetic

(* Two authored chart programs jointly cover the full two-hole telescope.
   A pair on the diagonal has two presentations, one through each chart. *)
Definition rcc_left_def:
  rcc_left = [(2n,[RVar 0;RAdd (RVar 0) (RVar 1)])]
End

Definition rcc_right_def:
  rcc_right = [(2n,[RAdd (RVar 0) (RVar 1);RVar 1])]
End

Theorem rcc_coordinates[simp]:
  rch_run rcc_left [x;y] = [x;x+y] /\ rch_run rcc_right [x;y] = [x+y;y]
Proof simp[rch_run_def,rch_values_def,rcc_left_def,rcc_right_def,rq_env_def,rc_eval_def]
QED

Theorem rcc_total_cover:
  if x <= y then rch_run rcc_left [x;y-x] = [x;y]
  else rch_run rcc_right [x-y;y] = [x;y]
Proof rw[] >> simp[] >> decide_tac
QED

Theorem rcc_overlap:
  (rch_run rcc_left [a;b] = rch_run rcc_right [c;d]) <=>
  c = 0 /\ b = 0 /\ a = d
Proof simp[] >> decide_tac
QED

Definition rcc_glue_def:
  rcc_glue l r x y = if x <= y then l x (y-x) else r (x-y) y
End

Theorem rcc_sections:
  (!n. l n 0 = r 0 n) <=>
   (?global. (!x y. global x (x+y) = l x y) /\ (!x y. global (x+y) y = r x y))
Proof
  eq_tac >> strip_tac
  >- (qexists_tac `rcc_glue l r` >> simp[rcc_glue_def] >> rw[] >> gvs[] >> `x = 0` by decide_tac >> gvs[]) >>
  metis_tac[ADD_CLAUSES]
QED

Theorem rcc_reconstruction:
  (!x y. global x (x+y) = l x y) /\ (!x y. global (x+y) y = r x y) ==>
    global = rcc_glue l r
Proof
  simp[FUN_EQ_THM,rcc_glue_def] >> strip_tac >> rpt gen_tac >> rw[] >>
  metis_tac[SUB_ADD,ADD_COMM,LESS_EQ_CASES]
QED

Theorem rcc_forecast:
  let at = \x y. hfc_screen G env p slots [x;y] cut;
      l = \x y. hfc_screen G env p (rch_slots 2 rcc_left slots) [x;y] cut;
      r = \x y. hfc_screen G env p (rch_slots 2 rcc_right slots) [x;y] cut in
    at = rcc_glue l r /\ (!n. l n 0 = r 0 n)
Proof
  simp[LET_THM,rch_screen] >> irule rcc_reconstruction >> simp[]
QED
