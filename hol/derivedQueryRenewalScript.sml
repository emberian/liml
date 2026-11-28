Theory derivedQueryRenewal
Ancestors
  derivedQueryRepair frontierReplay list option pair arithmetic sum

(* A rebuilt tape must itself be usable at the *next* change. The cells
   retain reached control as well as request and evidence. *)
Definition dq_record_def:
  dq_record step db 0 s = ([],s) /\
  dq_record step db (SUC n) s =
    case af_transition step db s of
      NONE => ([],s)
    | SOME ((q,a),v) =>
        let (cs,u) = dq_record step db n v in ((q,a,v)::cs,u)
End

Definition dq_renew_def:
  dq_renew step db 0 s cs = ([],s) /\
  dq_renew step db (SUC n) s [] = dq_record step db (SUC n) s /\
  dq_renew step db (SUC n) s ((q,a,v)::cs) =
    if db q = SOME a then
      let (tail,u) = dq_renew step db n v cs in ((q,a,v)::tail,u)
    else dq_record step db (SUC n) s
End

Theorem dq_record_links:
  !n s cs u. dq_record step db n s = (cs,u) ==> dq_links step s cs
Proof
  Induct >- simp[dq_record_def,dq_links_def] >>
  rpt gen_tac >> Cases_on `af_transition step db s`
  >- simp[dq_record_def,dq_links_def] >>
  PairCases_on `x` >> rw[dq_record_def] >> pairarg_tac >> gvs[dq_links_def] >>
  metis_tac[af_transition_iff]
QED

Theorem dq_record_walk:
  !n s. let (cs,u) = dq_record step db n s in
          (dq_rows cs,u) = af_walk step db n s
Proof
  Induct >- simp[dq_record_def,af_walk_def,dq_rows_def] >>
  gen_tac >> Cases_on `af_transition step db s`
  >- simp[dq_record_def,af_walk_def,dq_rows_def] >>
  PairCases_on `x` >> simp[dq_record_def,af_walk_def] >>
  Cases_on `dq_record step db n x2` >>
  first_x_assum (qspec_then `x2` mp_tac) >> simp[dq_rows_def] >>
  disch_then (SUBST1_TAC o SYM) >> simp[]
QED

(* Equality includes every newly chosen key and the saved state at each
   such key. In particular the caller can replace its outgoing dependencies
   rather than retaining the obsolete tail as compulsory evidence. *)
Theorem dq_renew_exact:
  !n cs s. dq_links step s cs ==>
    dq_renew step db n s cs = dq_record step db n s
Proof
  Induct >- simp[dq_renew_def,dq_record_def] >>
  Cases_on `cs` >- simp[dq_renew_def] >>
  PairCases_on `h` >> rw[dq_links_def,dq_renew_def] >>
  `af_transition step db s = SOME ((h0,h1),h2)` by simp[af_transition_iff] >>
  simp[dq_record_def]
QED

Theorem dq_renew_repeat:
  dq_links step s seed /\ dq_renew step first n s seed = (cs,u) ==>
    dq_renew step later k s cs = dq_record step later k s
Proof
  metis_tac[dq_renew_exact,dq_record_links]
QED

Datatype:
  dq_control = Choose | Branch num | Finished num
End

Definition dq_switch_def:
  dq_switch Choose = INR (0n,Branch) /\
  dq_switch (Branch n) = INR (SUC n,Finished) /\
  dq_switch (Finished v) = INL v
End

Definition dq_cut_def:
  dq_cut selector k = SOME (if k = 0 then selector else 7n)
End

Theorem dq_rerouted_value:
  let cells = [(0,0,Branch 0); (1,7,Finished 7)];
      before = dq_repair dq_switch (dq_cut 0) Choose 2 cells;
      after = dq_repair dq_switch (dq_cut 1) Choose 2 cells
  in dq_links dq_switch Choose cells /\
     dq_expose (λtrace v. v) dq_switch before = SOME 7 /\
     dq_expose (λtrace v. v) dq_switch after = SOME 7 /\
     dq_expose (λtrace v. MAP FST trace) dq_switch before = SOME [0;1] /\
     dq_expose (λtrace v. MAP FST trace) dq_switch after = SOME [0;2] /\
     dq_renew dq_switch (dq_cut 1) 2 Choose cells =
       ([(0,1,Branch 1);(2,7,Finished 7)],Finished 7)
Proof EVAL_TAC
QED
