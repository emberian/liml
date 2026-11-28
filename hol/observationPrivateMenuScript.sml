Theory observationPrivateMenu
Ancestors observationJointDialogue list pair option arithmetic

(* A caller sees a journal entry on success. Probing an absent name
   terminates the play without writing that entry. Menu order and repeated
   names carry no observation. *)
Definition opm_includes_def:
  opm_includes xs ys <=> EVERY (λq. MEM q ys) xs
End
Definition opm_same_def:
  opm_same 0 left read finish right see close past = (finish past = close past) /\
  opm_same (SUC n) left read finish right see close past =
    (finish past = close past /\ opm_includes (right past) (left past) /\
     EVERY (λq. MEM q (right past) /\ read past q = see past q /\
          opm_same n left read finish right see close (past ++ [(q,read past q)]))
       (left past))
End
Theorem opm_suc:
  opm_same (SUC n) l r f m s g h <=>
  f h = g h /\ (!q. MEM q (l h) <=> MEM q (m h)) /\
  !q. MEM q (l h) ==> r h q = s h q /\ opm_same n l r f m s g (h ++ [(q,r h q)])
Proof simp[opm_same_def,opm_includes_def,EVERY_MEM] >> metis_tac[]
QED
Theorem opm_common:
  !n h. opm_same n menu read finish menu see close h = ojd_same n menu read finish see close h
Proof Induct >> simp[opm_same_def,ojd_same_def,opm_includes_def,EVERY_MEM]
QED

Triviality opm_cons_11[simp]:
  ojd_cons x v = ojd_cons y w <=> x = y /\ v = w
Proof Cases_on `v` >> Cases_on `w` >> simp[ojd_cons_def,CONJ_ASSOC]
QED
Triviality opm_cons_stop[simp]:
  (ojd_cons x v <> ([],z)) /\ (([],z) <> ojd_cons x v)
Proof Cases_on `v` >> simp[ojd_cons_def]
QED
Theorem opm_sound:
  !n h. opm_same n l r f m s g h ==> !asks. LENGTH asks <= n ==>
    ojd_play asks l r f h = ojd_play asks m s g h
Proof
  Induct >- simp[opm_same_def,ojd_play_def] >>
  qx_gen_tac `past` >> pure_rewrite_tac[opm_suc] >> strip_tac >>
  Cases >- simp[ojd_play_def] >>
  rename1 `LENGTH (ask::rest) <= _` >>
  Cases_on `ask past` >- simp[ojd_play_def] >>
  qpat_x_assum `!q. MEM q _ <=> _` (qspec_then `x` assume_tac) >>
  qpat_x_assum `!q. MEM q _ ==> _` (qspec_then `x` mp_tac) >>
  Cases_on `MEM x (l past)` >> fs[] >> strip_tac >> gvs[ojd_play_def] >>
  first_x_assum irule >> asm_rewrite_tac[]
QED

Definition opm_script_def:
  opm_script qs = MAP (λq. K (SOME q)) qs
End
Theorem opm_script_complete:
  !n h. (!qs. LENGTH qs <= n ==>
    ojd_play (opm_script qs) l r f h = ojd_play (opm_script qs) m s g h) ==>
    opm_same n l r f m s g h
Proof
  Induct >- simp[opm_same_def,opm_script_def,ojd_play_def] >>
  gen_tac >> strip_tac >> simp_tac bool_ss [opm_suc] >>
  `f h = g h` by
    (first_x_assum (qspec_then `[]` mp_tac) >> simp[opm_script_def,ojd_play_def]) >>
  `!q. (MEM q (l h) <=> MEM q (m h)) /\ (MEM q (l h) ==> r h q = s h q)` by
    (gen_tac >> qpat_x_assum `!qs. _` (qspec_then `[q]` mp_tac) >>
     Cases_on `MEM q (l h)` >> Cases_on `MEM q (m h)` >>
     simp[opm_script_def,ojd_play_def,ojd_cons_def]) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  first_x_assum irule >> rpt strip_tac >>
  qpat_x_assum `!qs. _` (qspec_then `q::qs` mp_tac) >>
  simp[opm_script_def,ojd_play_def] >> metis_tac[]
QED
Theorem opm_all:
  opm_same n l r f m s g h <=>
  !asks. LENGTH asks <= n ==> ojd_play asks l r f h = ojd_play asks m s g h
Proof
  eq_tac >- metis_tac[opm_sound] >> strip_tac >> irule opm_script_complete >>
  simp[opm_script_def]
QED
Theorem opm_scripts:
  opm_same n l r f m s g h <=>
  !qs. LENGTH qs <= n ==> ojd_play (opm_script qs) l r f h = ojd_play (opm_script qs) m s g h
Proof
  reverse eq_tac >- metis_tac[opm_script_complete] >>
  strip_tac >> rpt strip_tac >> irule opm_sound >> simp[opm_script_def] >> metis_tac[]
QED

(* A divergent adaptive caller always has a fixed witness of at most
   the same length. Stops and finish-only distinctions include depth zero. *)
Theorem opm_no_adaptive_shortcut:
  ojd_play asks l r f h <> ojd_play asks m s g h ==>
  ?qs. LENGTH qs <= LENGTH asks /\
    ojd_play (opm_script qs) l r f h <> ojd_play (opm_script qs) m s g h
Proof metis_tac[opm_all,opm_scripts,LESS_EQ_REFL]
QED

(* A paid history and the continuation use the same hidden origin. The
   menu may depend on the origin at every original prefix of the journal. *)
Definition opm_origins_def:
  opm_origins menu read pin key src tape =
    FILTER (λi. pin i = key /\ ojd_replays (menu i) (read i) [] tape) src
End
Theorem opm_decoder:
  (?decode. !i asks. MEM i (opm_origins menu read pin key src tape) /\ LENGTH asks <= n ==>
    decode asks = ojd_play asks (menu i) (read i) (finish i) tape) <=>
  !i j. MEM i (opm_origins menu read pin key src tape) /\
        MEM j (opm_origins menu read pin key src tape) ==>
    opm_same n (menu i) (read i) (finish i) (menu j) (read j) (finish j) tape
Proof
  simp[opm_all] >> eq_tac >- metis_tac[] >> strip_tac >>
  Cases_on `opm_origins menu read pin key src tape` >> simp[] >>
  qexists_tac `λasks. ojd_play asks (menu h) (read h) (finish h) tape` >>
  gvs[] >> metis_tac[]
QED
