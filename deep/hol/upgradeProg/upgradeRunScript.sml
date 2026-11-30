(*
  The compiled programs, across the replacement of a running vat's code.

  counter1_prog is the counter that runs first.  counterU_prog is the
  binary that replaces it: the old process is stopped at any point, and
  counterU_prog is started on the same journal.  For each program,
  itree_semantics is the journalling vat whose resident is its turn
  (vatHost), and vatNode's sequential machine M (mrun) is what the node
  refines through any crashes.

    counter_binaries_agree   on every journal the old binary can have
                             written (no upgrade record in it), M on the
                             new program emits exactly what M on the old
                             program emits, and the two continue as hosts
                             of corresponding states: the new one holds
                             the old one's state, plus the records the old
                             code could not read
    counter_upgrade_run      across the upgrade record: M on the new
                             program emits the old binary's output on the
                             part before it, then the new code's on the
                             kept records and the rest
    counter_lax_differs      the tooth: on one journal (attach, press,
                             a By reply, upgrade) the new program shows
                             the counter at 2 and not waiting; its lax
                             twin emits nothing at the upgrade and keeps
                             waiting
    keeper_binaries_agree    as for the counter
    keeper_record_matters    the keeper's upgrade changes its answers, so
                             a journal that records the upgrade after a
                             request makes the binary answer it with the
                             old code
    keeper_old_consumed_upgrade  an upgrade record that reached the old
                             binary makes the new binary's replay differ
                             from what the old one emitted
*)
Theory upgradeRun
Ancestors
  upgrade residents counter1Trans counterUTrans counterLTrans keeper1Trans
  keeperUTrans counter1Prog counterUProg counterLProg keeper1Prog
  keeperUProg vatNode vatHostTree vatHost
Libs
  preamble

Definition rnums_def:
  rnums (r : word8 list) = MAP w2n r
End

Theorem strturn_rec:
  strturn t st (rec_str r) =
    (FST (t st (rnums r)), MAP rbytes (SND (t st (rnums r))))
Proof
  simp[strturn_def, rec_str_def, rnums_def, MAP_MAP_o, combinTheory.o_DEF,
       ORD_CHR, w2n_lt_256] >>
  pairarg_tac >> gvs[] >>
  gvs[SRULE [combinTheory.o_DEF] (GSYM MAP_MAP_o), ETA_AX]
QED

Theorem str_bytes_rbytes:
  str_bytes (rbytes l) = MAP n2w l
Proof
  simp[str_bytes_def, rbytes_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[ORD_CHR] >> rpt strip_tac >>
  simp[Once (GSYM n2w_mod)]
QED

Theorem run_state_strturn:
  ∀J st. run_state (strturn t) st J = FST (feed t st (MAP rnums J))
Proof
  Induct >> simp[run_state_def, feed_def, strturn_rec] >> rpt gen_tac >>
  Cases_on `t st (rnums h)` >> simp[] >>
  Cases_on `feed t q (MAP rnums J)` >> simp[]
QED

Theorem run_outs_strturn:
  ∀J st. run_outs (strturn t) st J =
         MAP (MAP n2w) (SND (feed t st (MAP rnums J)))
Proof
  Induct >> simp[run_outs_def, feed_def, strturn_rec] >> rpt gen_tac >>
  Cases_on `t st (rnums h)` >> simp[] >>
  Cases_on `feed t q (MAP rnums J)` >>
  simp[MAP_MAP_o, combinTheory.o_DEF, str_bytes_rbytes] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem run_outs_append:
  ∀A st. run_outs t st (A ++ B) =
         run_outs t st A ++ run_outs t (run_state t st A) B
Proof
  Induct >> simp[run_outs_def, run_state_def]
QED

Theorem run_state_append:
  ∀A st. run_state t st (A ++ B) = run_state t (run_state t st A) B
Proof
  Induct >> simp[run_state_def]
QED

Theorem rec_ok_long:
  EVERY rec_ok J ⇒ EVERY (λr. 6 ≤ LENGTH r) (MAP rnums J)
Proof
  simp[EVERY_MAP, rnums_def, rec_ok_def, EVERY_MEM]
QED

(* ---------- the counter ---------- *)

Theorem counter_binaries_agree:
  EVERY rec_ok J ∧ EVERY (λr. ¬isup (rmsg (rnums r))) J ⇒
  run_outs counteru_str counteru_init J = run_outs counter1_str counter1_init J ∧
  run_state counteru_str counteru_init J =
    (FST (run_state counter1_str counter1_init J),
     Old (SND (run_state counter1_str counter1_init J))
         (FILTER ckeep (MAP (rmsg o rnums) J))) ∧
  (∀g t. mrun (itree_semantics counter1_prog) J g t ⇒
         g ≼ run_outs counter1_str counter1_init J) ∧
  (∀g t. mrun (itree_semantics counterU_prog) J g t ⇒
         g ≼ run_outs counter1_str counter1_init J) ∧
  (∃t. mrun (itree_semantics counter1_prog) J
          (run_outs counter1_str counter1_init J) t ∧
       host_tree counter1_str (run_state counter1_str counter1_init J) [] t) ∧
  (∃t. mrun (itree_semantics counterU_prog) J
          (run_outs counter1_str counter1_init J) t ∧
       host_tree counteru_str (run_state counteru_str counteru_init J) [] t)
Proof
  strip_tac >>
  `EVERY (λr. 6 ≤ LENGTH r ∧ ¬isup (rmsg r)) (MAP rnums J)`
    by (imp_res_tac rec_ok_long >> gvs[EVERY_MAP, EVERY_MEM]) >>
  `run_outs counteru_str counteru_init J =
     run_outs counter1_str counter1_init J ∧
   run_state counteru_str counteru_init J =
     (FST (run_state counter1_str counter1_init J),
      Old (SND (run_state counter1_str counter1_init J))
          (FILTER ckeep (MAP (rmsg o rnums) J)))`
    by (simp[counteru_str_def, counter1_str_def, counteru_init_def,
             counter1_init_def, run_outs_strturn, run_state_strturn, cup_def] >>
        drule (INST_TYPE [alpha |-> ``:unit cst``, beta |-> ``:num cst``]
                 coloured_vturn_old) >>
        disch_then (assume_tac o GEN_ALL) >> simp[MAP_MAP_o]) >>
  rpt conj_tac >> TRY (first_x_assum ACCEPT_TAC)
  >- (rpt strip_tac >> drule (CONJUNCT1 counter1_prog_mrun) >>
      simp[counter1_boot_def])
  >- (rpt strip_tac >> drule (CONJUNCT1 counterU_prog_mrun) >>
      simp[counteru_boot_def])
  >- (drule (CONJUNCT2 counter1_prog_mrun) >> simp[counter1_boot_def])
  >- (drule (CONJUNCT2 counterU_prog_mrun) >> simp[counteru_boot_def])
QED


(* across the upgrade record u: what the old binary emitted on J1, then the
   new code; the vat continues as the host of version 2 in the state the
   new code reaches on the kept records of J1 followed by J2 *)
Theorem counter_upgrade_run:
  EVERY rec_ok (J1 ++ u :: J2) ∧ EVERY (λr. ¬isup (rmsg (rnums r))) J1 ∧
  isup (rmsg (rnums u)) ⇒
  ∃t G2.
    mrun (itree_semantics counterU_prog) (J1 ++ u :: J2)
      (run_outs counter1_str counter1_init J1 ++ G2) t ∧
    host_tree counteru_str
      (FOLDL MAX 0 (MAP (rcol o rnums) (J1 ++ u :: J2)),
       New (FST (feed c2 (cmig (FST (feed c1 cinit (MAP (rmsg o rnums) J1))))
                  (FILTER ckeep (MAP (rmsg o rnums) J1) ++
                   MAP (rmsg o rnums) J2)))) [] t
Proof
  strip_tac >>
  drule (CONJUNCT2 counterU_prog_mrun) >> strip_tac >>
  `EVERY rec_ok J1` by gvs[] >>
  drule_all counter_binaries_agree >> strip_tac >>
  qexistsl_tac [`t'`, `run_outs counteru_str
                         (run_state counteru_str counteru_init J1) (u::J2)`] >>
  gvs[counteru_boot_def, run_outs_append] >>
  `run_state counteru_str counteru_init (J1 ++ u :: J2) =
     (FOLDL MAX 0 (MAP (rcol o rnums) (J1 ++ u :: J2)),
      New (FST (feed c2 (cmig (FST (feed c1 cinit (MAP (rmsg o rnums) J1))))
                 (FILTER ckeep (MAP (rmsg o rnums) J1) ++
                  MAP (rmsg o rnums) J2))))`
    suffices_by (strip_tac >> gvs[]) >>
  simp[counteru_str_def, counteru_init_def, run_state_strturn, cup_def] >>
  `EVERY (λr. 6 ≤ LENGTH r) (MAP rnums J1 ++ rnums u :: MAP rnums J2)`
    by gvs[EVERY_MAP, EVERY_MEM, rnums_def, rec_ok_def] >>
  `EVERY (λr. ¬isup (rmsg r)) (MAP rnums J1)` by gvs[EVERY_MAP] >>
  drule_all (INST_TYPE [alpha |-> ``:unit cst``, beta |-> ``:num cst``]
               coloured_vturn_run) >>
  disch_then (assume_tac o GEN_ALL) >> simp[MAP_MAP_o]
QED

(* ---------- the tooth: the lax twin loses the reply ---------- *)

(* a 64-byte record from sender snd *)
Definition mkrec_def:
  mkrec (snd:num) (kind:num) (args:num list) : word8 list =
    MAP n2w (TAKE 64 ([1; snd; 0; 0; 0; kind] ++ args ++ REPLICATE 64 0))
End

(* attach to surface 2, a press on [ +1 ], the keeper's By 2 (which the old
   counter cannot read), the upgrade *)
Definition tooth_journal_def:
  tooth_journal =
    [mkrec 1 5 [2; 1; 0]; mkrec 1 1 [2; 1; 0; 1; 0; 0];
     mkrec 7 22 [0; 2; 2]; mkrec 255 20 []]
End

Definition vnew_def:
  vnew (New s) = SOME s ∧ vnew (Old s pk) = NONE
End

Theorem tooth_journal_ok:
  EVERY rec_ok tooth_journal
Proof
  EVAL_TAC
QED

Theorem counter_lax_differs:
  OPTION_MAP (λs. (s.n, s.wait, s.note))
    (vnew (SND (run_state counteru_str counteru_init tooth_journal))) =
    SOME (2, NONE, 3) ∧
  OPTION_MAP (λs. (s.n, s.wait, s.note))
    (vnew (SND (run_state counterl_str counteru_init tooth_journal))) =
    SOME (0, SOME (0, KAdd), 1) ∧
  ∃G G' t t'.
    mrun (itree_semantics counterU_prog) tooth_journal G t ∧
    mrun (itree_semantics counterL_prog) tooth_journal G' t' ∧
    G ≠ G'
Proof
  conj_tac >- EVAL_TAC >> conj_tac >- EVAL_TAC >>
  assume_tac tooth_journal_ok >>
  drule (CONJUNCT2 counterU_prog_mrun) >> strip_tac >>
  drule (CONJUNCT2 counterL_prog_mrun) >> strip_tac >>
  first_x_assum (irule_at Any) >> first_x_assum (irule_at Any) >>
  EVAL_TAC
QED

(* ---------- the keeper ---------- *)

Theorem keeper_binaries_agree:
  EVERY rec_ok J ∧ EVERY (λr. ¬isup (rmsg (rnums r))) J ⇒
  run_outs keeperu_str keeperu_init J = run_outs keeper1_str keeper1_init J ∧
  run_state keeperu_str keeperu_init J =
    (FST (run_state keeper1_str keeper1_init J),
     Old (SND (run_state keeper1_str keeper1_init J)) []) ∧
  (∀g t. mrun (itree_semantics keeperU_prog) J g t ⇒
         g ≼ run_outs keeper1_str keeper1_init J) ∧
  (∃t. mrun (itree_semantics keeper1_prog) J
          (run_outs keeper1_str keeper1_init J) t ∧
       host_tree keeper1_str (run_state keeper1_str keeper1_init J) [] t) ∧
  (∃t. mrun (itree_semantics keeperU_prog) J
          (run_outs keeper1_str keeper1_init J) t ∧
       host_tree keeperu_str (run_state keeperu_str keeperu_init J) [] t)
Proof
  strip_tac >>
  `EVERY (λr. 6 ≤ LENGTH r ∧ ¬isup (rmsg r)) (MAP rnums J)`
    by (imp_res_tac rec_ok_long >> gvs[EVERY_MAP, EVERY_MEM]) >>
  `run_outs keeperu_str keeperu_init J =
     run_outs keeper1_str keeper1_init J ∧
   run_state keeperu_str keeperu_init J =
     (FST (run_state keeper1_str keeper1_init J),
      Old (SND (run_state keeper1_str keeper1_init J)) [])`
    by (simp[keeperu_str_def, keeper1_str_def, keeperu_init_def,
             keeper1_init_def, run_outs_strturn, run_state_strturn, kup_def] >>
        drule (INST_TYPE [alpha |-> ``:kst``, beta |-> ``:kst``]
                 coloured_vturn_old) >>
        disch_then (assume_tac o GEN_ALL) >> simp[MAP_MAP_o]) >>
  rpt conj_tac >> TRY (first_x_assum ACCEPT_TAC)
  >- (rpt strip_tac >> drule (CONJUNCT1 keeperU_prog_mrun) >>
      simp[keeperu_boot_def])
  >- (drule (CONJUNCT2 keeper1_prog_mrun) >> simp[keeper1_boot_def])
  >- (drule (CONJUNCT2 keeperU_prog_mrun) >> simp[keeperu_boot_def])
QED

(* the keeper's binary on two journals that differ only in where the
   upgrade is recorded: the request is answered Yes (old code) on one and
   By 2 (new code) on the other *)
Theorem keeper_record_matters:
  run_outs keeperu_str keeperu_init [mkrec 3 21 [0; 0]; mkrec 255 20 []] ≠
  run_outs keeperu_str keeperu_init [mkrec 255 20 []; mkrec 3 21 [0; 0]]
Proof
  EVAL_TAC
QED

(* The upgrade record must not reach the old binary.  If it does, the old
   keeper ignores it and answers the next request with old code; the new
   binary replaying that journal switches at the record and answers the
   same request with new code: a different message at the same index of its
   output, which the spool transport refuses (board_ffi.c, exit 6).  So the
   hypothesis of keeper_binaries_agree cannot be dropped. *)
Theorem keeper_old_consumed_upgrade:
  run_outs keeper1_str keeper1_init [mkrec 255 20 []; mkrec 3 21 [0; 0]] ≠
  run_outs keeperu_str keeperu_init [mkrec 255 20 []; mkrec 3 21 [0; 0]]
Proof
  EVAL_TAC
QED
