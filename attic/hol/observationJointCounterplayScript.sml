Theory observationJointCounterplay
Ancestors observationJointController list pair arithmetic option

(* Every preceding receipt belongs to one replay from entry. At the last
   control an observed return or an offered coordinate supplies the actual
   two disagreeing values. All three pieces are portable certificate data. *)
Datatype:
  ojx_clash = OJXReturn 'v 'v | OJXAnswer 'q 'r 'r
End

Definition ojx_at_def:
  ojx_at menu read finish see close c (OJXReturn u v) =
    (finish c = u /\ close c = v /\ u <> v) /\
  ojx_at menu read finish see close c (OJXAnswer q u v) =
    (MEM q (menu c) /\ read c q = u /\ see c q = v /\ u <> v)
End

Definition ojx_check_def:
  ojx_check menu delta read finish see close c [] clash =
    ojx_at menu read finish see close c clash /\
  ojx_check menu delta read finish see close c ((q,r)::rest) clash =
    (MEM q (menu c) /\ read c q = r /\ see c q = r /\
     ojx_check menu delta read finish see close (delta c q r) rest clash)
End

Theorem ojx_preserve:
  (!n. ojs_safe n menu delta read finish see close c) ==>
  !qs clash. ~ojx_check menu delta read finish see close c qs clash
Proof
  `!qs c clash. (!n. ojs_safe n menu delta read finish see close c) ==>
           ~ojx_check menu delta read finish see close c qs clash` suffices_by metis_tac[] >>
  Induct >- (rpt gen_tac >> strip_tac >> Cases_on `clash` >>
             imp_res_tac ojs_forever >> simp[ojx_check_def,ojx_at_def] >> metis_tac[]) >>
  Cases >> rpt gen_tac >> strip_tac >> simp[ojx_check_def] >>
  imp_res_tac ojs_forever >> metis_tac[]
QED

Theorem ojx_obstruction:
  !n c. ~ojs_safe n menu delta read finish see close c ==>
    ?qs clash. LENGTH qs <= n /\ ojx_check menu delta read finish see close c qs clash
Proof
  Induct
  >- (simp[ojs_safe_def] >> rpt strip_tac >>
      qexists_tac `OJXReturn (finish c) (close c)` >>
      simp[ojx_check_def,ojx_at_def]) >>
  gen_tac >> strip_tac >>
  Cases_on `finish c = close c`
  >| [ALL_TAC, map_every qexists_tac [`[]`,`OJXReturn (finish c) (close c)`] >>
                simp[ojx_check_def,ojx_at_def]] >>
  fs[ojs_safe_def,EVERY_MEM] >>
  Cases_on `read c q = see c q` >| [
    qpat_x_assum `!c. _` (qspec_then `delta c q (see c q)` mp_tac) >> simp[] >> strip_tac >>
    map_every qexists_tac [`(q,read c q)::qs`,`clash`] >> simp[ojx_check_def],
    map_every qexists_tac [`[]`,`OJXAnswer q (read c q) (see c q)`] >>
    simp[ojx_check_def,ojx_at_def]]
QED

Theorem ojx_two_certificates:
  MEM entry controls /\ ojs_closed controls menu delta read ==>
  ((?states. ojs_cert menu delta read finish see close entry states) <=>
    ~?qs clash. ojx_check menu delta read finish see close entry qs clash)
Proof
  strip_tac >> drule_all ojs_cert_complete >> disch_then (qspecl_then [`see`,`finish`,`close`] SUBST1_TAC) >>
  metis_tac[ojx_preserve,ojx_obstruction]
QED
