Theory continuationShortestProbe
Ancestors continuationProbe conversionSpineFusion While list option arithmetic

(* Explore one length at a time. Within a level cdp_search stops at the first
   successful branch in alphabet order. No list of all words is constructed.
   The empty word examines the initial cut before sending a command. *)
Definition csp_level_def:
  csp_level 0 a d = (if d [] then SOME [] else NONE) /\
  csp_level (SUC n) a d =
    cdp_search (λh. OPTION_MAP (CONS h) (csp_level n a (λw. d (h::w)))) a
End

Theorem csp_level_none:
  !n d. csp_level n a d = NONE <=>
        !w. LENGTH w = n /\ EVERY (λj. MEM j a) w ==> ~d w
Proof
  Induct >- (gen_tac >> Cases_on `d []` >> simp[csp_level_def]) >>
  gen_tac >> simp[csp_level_def,cdp_search_none] >> eq_tac
  >- (strip_tac >> gen_tac >> Cases_on `w` >> simp[] >>
      strip_tac >> first_x_assum (qspec_then `h` mp_tac) >> simp[] >>
      disch_then (qspec_then `t` mp_tac) >> simp[]) >>
  strip_tac >> gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum (qspec_then `h::w` mp_tac) >> simp[]
QED

Theorem csp_level_sound:
  !n d w. csp_level n a d = SOME w ==>
          LENGTH w = n /\ EVERY (λj. MEM j a) w /\ d w
Proof
  Induct >- (gen_tac >> Cases_on `d []` >> simp[csp_level_def]) >>
  rpt gen_tac >> simp[csp_level_def] >>
  disch_then (strip_assume_tac o MATCH_MP cdp_search_sound) >>
  fs[OPTION_MAP_EQ_SOME] >> gvs[] >>
  first_x_assum (qspecl_then [`λw. d (x::w)`,`z`] mp_tac) >> simp[]
QED

Definition csp_depth_def:
  csp_depth a d = LEAST n. IS_SOME (csp_level n a d)
End

Definition csp_choose_def:
  csp_choose a d = csp_level (csp_depth a d) a d
End

Theorem csp_depth_loop:
  csp_depth a d = WHILE (λn. csp_level n a d = NONE) SUC 0
Proof simp[csp_depth_def,LEAST_DEF,combinTheory.o_DEF]
QED

Triviality csp_count[simp]:
  !n. FUNPOW SUC n 0 = n
Proof Induct >> simp[FUNPOW_SUC,FUNPOW]
QED

Theorem csp_depth_terminates:
  (?w. EVERY (λj. MEM j a) w /\ d w) ==>
  OWHILE (λn. csp_level n a d = NONE) SUC 0 = SOME (csp_depth a d)
Proof
  strip_tac >>
  `IS_SOME (csp_level (LENGTH w) a d)` by (simp[IS_SOME_EQ_NOT_NONE,csp_level_none] >> metis_tac[]) >>
  simp[OWHILE_def,csp_depth_def,IS_SOME_EQ_NOT_NONE] >>
  metis_tac[IS_SOME_EQ_NOT_NONE]
QED

Theorem csp_choose_shortest:
  (?w. EVERY (λj. MEM j a) w /\ d w) ==>
  ?p. csp_choose a d = SOME p /\ EVERY (λj. MEM j a) p /\ d p /\
      (!q. EVERY (λj. MEM j a) q /\ LENGTH q < LENGTH p ==> ~d q)
Proof
  strip_tac >>
  `IS_SOME (csp_level (LENGTH w) a d)` by (simp[IS_SOME_EQ_NOT_NONE,csp_level_none] >> metis_tac[]) >>
  mp_tac (Q.SPEC `λn. IS_SOME (csp_level n a d)` LEAST_EXISTS_IMP) >>
  simp[GSYM csp_depth_def] >> strip_tac >>
  Cases_on `csp_level (csp_depth a d) a d` >> fs[csp_choose_def] >>
  drule csp_level_sound >> strip_tac >> simp[] >>
  metis_tac[csp_level_none]
QED

(* Both cut inspectors, both resident steppers, and the decision procedure
   are parameters. A finite state analysis may supply the decision; searching
   for an arbitrary distinguishing word on a genuinely equal pair would loop. *)
Definition csp_probe_def:
  csp_probe a same cut step x cut' step' y =
    if same x y then NONE
    else csp_choose a (λp. csf_trace cut step x p <> csf_trace cut' step' y p)
End

Definition csp_agree_def:
  csp_agree a cut step x cut' step' y <=>
    !p. EVERY (λi. MEM i a) p ==> csf_trace cut step x p = csf_trace cut' step' y p
End

Theorem csp_probe_relative_shortest:
  (same x y <=> csp_agree a cut step x cut' step' y) /\ ~same x y ==>
  ?p. csp_probe a same cut step x cut' step' y = SOME p /\ EVERY (λi. MEM i a) p /\
      csf_trace cut step x p <> csf_trace cut' step' y p /\
      (!q. EVERY (λi. MEM i a) q /\ LENGTH q < LENGTH p ==>
           csf_trace cut step x q = csf_trace cut' step' y q)
Proof
  strip_tac >>
  `?p. EVERY (λi. MEM i a) p /\ csf_trace cut step x p <> csf_trace cut' step' y p`
    by (fs[csp_agree_def] >> metis_tac[]) >>
  qspecl_then [`a`,`λp. csf_trace cut step x p <> csf_trace cut' step' y p`]
    mp_tac (Q.GENL [`a`,`d`] csp_choose_shortest) >>
  simp[csp_probe_def] >> metis_tac[]
QED

Theorem csp_probe_relative_none:
  (same x y <=> csp_agree a cut step x cut' step' y) ==>
  (csp_probe a same cut step x cut' step' y = NONE <=> csp_agree a cut step x cut' step' y)
Proof
  strip_tac >> Cases_on `same x y` >- fs[csp_probe_def] >>
  drule_all csp_probe_relative_shortest >> strip_tac >> fs[]
QED

Theorem csp_probe_relative_terminates:
  (same x y <=> csp_agree a cut step x cut' step' y) /\ ~same x y ==>
  let d = λp. csf_trace cut step x p <> csf_trace cut' step' y p in
    OWHILE (λn. csp_level n a d = NONE) SUC 0 = SOME (csp_depth a d)
Proof
  strip_tac >> simp[LET_THM] >> irule csp_depth_terminates >>
  fs[csp_agree_def] >> metis_tac[]
QED

(* Infinite input domains can also have a finite distinguishing vocabulary.
   A client proving this coverage obligation obtains a globally shortest
   word over its finite list of representatives. *)
Theorem csp_probe_covered_shortest:
  (same x y <=> csp_agree a cut step x cut' step' y) /\ ~same x y /\
  (!w. csf_trace cut step x w <> csf_trace cut' step' y w ==>
    ?q. EVERY (λi. MEM i a) q /\ LENGTH q <= LENGTH w /\
        csf_trace cut step x q <> csf_trace cut' step' y q) ==>
  ?p. csp_probe a same cut step x cut' step' y = SOME p /\ EVERY (λi. MEM i a) p /\
      csf_trace cut step x p <> csf_trace cut' step' y p /\
      (!q. LENGTH q < LENGTH p ==> csf_trace cut step x q = csf_trace cut' step' y q)
Proof strip_tac >> drule_all csp_probe_relative_shortest >> metis_tac[LESS_EQ_LESS_TRANS]
QED

Triviality csp_witness:
  (!i. MEM i a) /\ ~csf_equivalent cut step x cut' step' y ==>
  ?p. EVERY (λi. MEM i a) p /\ csf_trace cut step x p <> csf_trace cut' step' y p
Proof simp[csf_equivalent_def,EVERY_MEM] >> metis_tac[]
QED

Theorem csp_probe_shortest:
  (!i. MEM i a) /\ (same x y <=> csf_equivalent cut step x cut' step' y) /\ ~same x y ==>
  ?p. csp_probe a same cut step x cut' step' y = SOME p /\
      csf_trace cut step x p <> csf_trace cut' step' y p /\
      (!q. LENGTH q < LENGTH p ==> csf_trace cut step x q = csf_trace cut' step' y q)
Proof
  strip_tac >>
  `?p. EVERY (λi. MEM i a) p /\ csf_trace cut step x p <> csf_trace cut' step' y p`
    by metis_tac[csp_witness] >>
  qspecl_then [`a`,`λp. csf_trace cut step x p <> csf_trace cut' step' y p`]
    mp_tac (Q.GENL [`a`,`d`] csp_choose_shortest) >>
  simp[csp_probe_def,EVERY_MEM] >> metis_tac[]
QED

Theorem csp_probe_none:
  (!i. MEM i a) /\ (same x y <=> csf_equivalent cut step x cut' step' y) ==>
  (csp_probe a same cut step x cut' step' y = NONE <=> csf_equivalent cut step x cut' step' y)
Proof
  strip_tac >> Cases_on `same x y` >- fs[csp_probe_def] >>
  metis_tac[csp_probe_shortest,NOT_SOME_NONE]
QED

Theorem csp_probe_terminates:
  (!i. MEM i a) /\ (same x y <=> csf_equivalent cut step x cut' step' y) /\ ~same x y ==>
  let d = λp. csf_trace cut step x p <> csf_trace cut' step' y p in
    OWHILE (λn. csp_level n a d = NONE) SUC 0 = SOME (csp_depth a d)
Proof
  strip_tac >> simp[LET_THM] >> irule csp_depth_terminates >>
  fs[csf_equivalent_def,EVERY_MEM] >> metis_tac[]
QED
