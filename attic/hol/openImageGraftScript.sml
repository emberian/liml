Theory openImageGraft
Ancestors
  openImage arithmetic list alist pair option rich_list combin

Definition og_shift_def:
  og_shift off (OIStop bias gain clock) = OIStop bias gain clock /\
  og_shift off (OIPut g bias gain clock) = OIPut g bias gain clock /\
  og_shift off (OIAsk key cases fallback) =
    OIAsk key (MAP (λ(r,p). (r,off+p)) cases) (off+fallback)
End

(* Adding a key which formerly took the fallback changes only that key.
   Replacing an explicit case retains the unique-keys invariant. *)
Definition og_cases_def:
  og_cases reply dest cases = (reply,dest)::FILTER (λ(r,p). r <> reply) cases
End

Definition og_redirect_def:
  og_redirect reply dest (OIAsk key cases fallback) =
    OIAsk key (og_cases reply dest cases) fallback /\
  og_redirect reply dest (OIStop bias gain clock) = OIStop bias gain clock /\
  og_redirect reply dest (OIPut g bias gain clock) = OIPut g bias gain clock
End

Definition og_patch_def:
  og_patch [] site reply dest = [] /\
  og_patch (h::t) 0 reply dest = og_redirect reply dest h::t /\
  og_patch (h::t) (SUC site) reply dest = h::og_patch t site reply dest
End

Definition og_table_def:
  og_table host site reply donor entry =
    og_patch host site reply (LENGTH host + entry) ++ MAP (og_shift (LENGTH host)) donor
End

Definition og_install_def:
  og_install host start site reply donor entry =
    if oi_image_ok host start /\ oi_image_ok donor entry then
      case oi_fetch host site of SOME (OIAsk key cases fallback) =>
        SOME (og_table host site reply donor entry) | _ => NONE
    else NONE
End

Theorem og_install_exact:
  og_install host start site reply donor entry = SOME joined <=>
  oi_image_ok host start /\ oi_image_ok donor entry /\
  (?q branches d. oi_fetch host site = SOME (OIAsk q branches d)) /\
  joined = og_table host site reply donor entry
Proof
  rw[og_install_def] >> Cases_on `oi_fetch host site` >> simp[] >>
  Cases_on `x` >> simp[] >> metis_tac[]
QED

Theorem og_cases_dispatch:
  oi_next (og_cases reply dest cases) fallback a =
    if a = reply then dest else oi_next cases fallback a
Proof
  simp[oi_next_def,og_cases_def,ALOOKUP_def,ALOOKUP_FILTER] >> rw[] >> simp[]
QED

Theorem og_patch_len[simp]:
  !host site. LENGTH (og_patch host site reply dest) = LENGTH host
Proof
  Induct >> simp[og_patch_def] >> Cases_on `site` >> simp[og_patch_def]
QED

Triviality og_keys_filter:
  !cases. MAP FST (FILTER (λ(r,p). r <> reply) cases) =
          FILTER (λr. r <> reply) (MAP FST cases)
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[] >> rw[] >> simp[]
QED

Triviality og_shift_keys:
  !cases. MAP FST (MAP (λ(r,p). (r,off+p)) cases) = MAP FST cases
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[]
QED

Theorem og_shift_ok:
  oi_node_ok n nd ==> oi_node_ok (off+n) (og_shift off nd)
Proof
  Cases_on `nd` >> simp[og_shift_def,oi_node_ok_def,og_shift_keys] >>
  pure_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem og_node_weaken:
  n <= m /\ oi_node_ok n nd ==> oi_node_ok m nd
Proof
  Cases_on `nd` >> simp[oi_node_ok_def,EVERY_MEM,FORALL_PROD] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem og_redirect_ok:
  oi_node_ok n nd /\ dest < n ==> oi_node_ok n (og_redirect reply dest nd)
Proof
  Cases_on `nd` >> simp[og_redirect_def,oi_node_ok_def,og_cases_def,og_keys_filter,
                        MEM_FILTER,FILTER_ALL_DISTINCT,EVERY_MEM,FORALL_PROD] >> metis_tac[FILTER_ALL_DISTINCT]
QED

Theorem og_patch_ok:
  !host site. EVERY (oi_node_ok n) host /\ dest < n ==>
              EVERY (oi_node_ok n) (og_patch host site reply dest)
Proof
  Induct >> simp[og_patch_def] >> Cases_on `site` >> simp[og_patch_def] >>
  metis_tac[og_redirect_ok]
QED

Theorem og_table_ok:
  oi_image_ok host start /\ oi_image_ok donor entry ==>
  oi_image_ok (og_table host site reply donor entry) start
Proof
  simp[oi_image_ok_def,og_table_def] >> strip_tac >> conj_tac
  >- (irule og_patch_ok >> simp[EVERY_MEM] >>
      metis_tac[EVERY_MEM,og_node_weaken,LESS_EQ_ADD,ADD_COMM]) >>
  pure_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >>
  metis_tac[EVERY_MEM,og_shift_ok,ADD_COMM]
QED

Theorem og_install_ok:
  og_install host start site reply donor entry = SOME joined ==>
  oi_image_ok joined start
Proof
  metis_tac[og_install_exact,og_table_ok]
QED

Triviality og_fetch_at:
  !code i. oi_fetch code i = if i < LENGTH code then SOME (EL i code) else NONE
Proof
  Induct >> simp[oi_fetch_def] >> Cases_on `i` >> simp[oi_fetch_def]
QED

Theorem og_patch_fetch:
  !host i site. oi_fetch (og_patch host site reply dest) i =
      if i = site then OPTION_MAP (og_redirect reply dest) (oi_fetch host i)
      else oi_fetch host i
Proof
  Induct >> simp[og_patch_def,oi_fetch_def] >> Cases_on `site` >> Cases_on `i` >>
  simp[og_patch_def,oi_fetch_def]
QED

Theorem og_fetch_host:
  pc < LENGTH host ==>
  oi_fetch (og_table host site reply donor entry) pc =
    if pc = site then OPTION_MAP (og_redirect reply (LENGTH host + entry)) (oi_fetch host pc)
    else oi_fetch host pc
Proof
  strip_tac >>
  `oi_fetch (og_table host site reply donor entry) pc =
   oi_fetch (og_patch host site reply (LENGTH host + entry)) pc`
    by simp[og_table_def,og_fetch_at,EL_APPEND_EQN] >>
  simp[og_patch_fetch]
QED

Theorem og_fetch_donor:
  oi_fetch (og_table host site reply donor entry) (LENGTH host + pc) =
  OPTION_MAP (og_shift (LENGTH host)) (oi_fetch donor pc)
Proof
  simp[og_table_def,og_fetch_at,EL_APPEND_EQN] >> rw[] >> simp[EL_MAP]
QED

Theorem og_host_dispatch:
  pc < LENGTH host /\ oi_advance host pc q a = SOME u ==>
  oi_advance (og_table host site reply donor entry) pc q a =
    SOME (if pc = site /\ a = reply then LENGTH host + entry else u)
Proof
  simp[oi_advance_def] >> strip_tac >> simp[og_fetch_host] >>
  Cases_on `oi_fetch host pc` >> gvs[] >> Cases_on `x` >>
  gvs[og_redirect_def,og_cases_dispatch] >> rw[] >> gvs[og_redirect_def,og_cases_dispatch]
QED

Theorem og_next_shift:
  oi_next (MAP (λ(r,p). (r,off+p)) cs) (off+d) r =
  off + oi_next cs d r
Proof
  simp[oi_next_def,ALOOKUP_MAP] >> Cases_on `ALOOKUP cs r` >> simp[]
QED

(* Output PCs are local addresses; tape offsets in OIEdit and OIStale
   are positions in the archive and stay fixed. *)
Definition og_out_def:
  og_out off OIBad = OIBad /\
  og_out off (OIEdit n) = OIEdit n /\
  og_out off (OIStale n) = OIStale n /\
  og_out off (OIParked pc q) = OIParked (off+pc) q /\
  og_out off (OIYield pc) = OIYield (off+pc) /\
  og_out off (OIValue pc x) = OIValue (off+pc) x /\
  og_out off (OIWrote pc g x) = OIWrote (off+pc) g x /\
  og_out off (OIDenied pc g) = OIDenied (off+pc) g
End

Definition og_turn_def:
  og_turn off (OIAt out) = OIAt (og_out off out) /\
  og_turn off (OIMove pc q a b) = OIMove (off+pc) q a b
End

Theorem og_shift_step:
  (!p. oi_fetch whole (off+p) = OPTION_MAP (og_shift off) (oi_fetch donor p)) ==>
  oi_step whole facts grants (off+pc) tape =
  og_turn off (oi_step donor facts grants pc tape)
Proof
  strip_tac >> simp[oi_step_def] >>
  Cases_on `oi_fetch donor pc` >> simp[og_out_def,og_turn_def] >>
  Cases_on `x` >> simp[og_shift_def,og_out_def,og_turn_def] >>
  BasicProvers.every_case_tac >>
  simp[og_next_shift,og_out_def,og_turn_def] >> metis_tac[og_next_shift,ADD_COMM]
QED

Theorem og_shift_drive:
  (!p. oi_fetch whole (off+p) = OPTION_MAP (og_shift off) (oi_fetch donor p)) ==>
  !fuel pc tape.
    oi_drive whole facts grants fuel (off+pc) tape =
    ((og_out off) ## I) (oi_drive donor facts grants fuel pc tape)
Proof
  strip_tac >>
  `!p t. oi_step whole facts grants (off+p) t = og_turn off (oi_step donor facts grants p t)`
    by metis_tac[og_shift_step] >>
  Induct >> rpt gen_tac >> asm_rewrite_tac[oi_drive_def] >>
  Cases_on `oi_step donor facts grants pc tape` >>
  simp[og_turn_def,og_out_def] >> metis_tac[ADD_COMM]
QED

Theorem og_out_injective[simp]:
  og_out off x = og_out off y <=> x = y
Proof
  Cases_on `x` >> Cases_on `y` >> simp[og_out_def]
QED

Theorem og_shift_drive_exact:
  (!p. oi_fetch whole (off+p) = OPTION_MAP (og_shift off) (oi_fetch donor p)) ==>
  (oi_drive whole facts grants fuel (off+pc) tape = (og_out off x,log) <=>
   oi_drive donor facts grants fuel pc tape = (x,log))
Proof
  strip_tac >>
  `oi_drive whole facts grants fuel (off+pc) tape =
   ((og_out off) ## I) (oi_drive donor facts grants fuel pc tape)`
    by metis_tac[og_shift_drive] >>
  asm_rewrite_tac[] >> Cases_on `oi_drive donor facts grants fuel pc tape` >>
  simp[og_out_injective] >> metis_tac[]
QED

(* Replay only until the first use of the selected host branch. Visiting
   another reply of the very same question is permitted. Every accepted
   event includes both its archived answer and its current clock bit. *)
Definition og_prefix_def:
  og_prefix host site reply (facts:(num # num # bool) list) pc [] = SOME pc /\
  og_prefix host site reply facts pc ((q,a,b)::t) =
    if (pc = site /\ a = reply) \/ ALOOKUP facts q <> SOME (a,b) then NONE
    else case oi_advance host pc q a of
           NONE => NONE
         | SOME u => og_prefix host site reply facts u t
End

Definition og_redirect_law_def:
  og_redirect_law host joined site reply dest <=>
   !pc q a u. pc < LENGTH host /\ oi_advance host pc q a = SOME u ==>
     oi_advance joined pc q a = SOME (if pc = site /\ a = reply then dest else u)
End

Theorem og_archive_splice:
  oi_image_ok host start /\ og_redirect_law host joined site reply dest ==>
  !t pc m n. pc < LENGTH host /\ og_prefix host site reply facts pc t = SOME m ==>
  oi_load host joined facts pc pc n (t ++ rest) =
    let (z,kept) = oi_load host joined facts m m (n + LENGTH t) rest
    in (z,t ++ kept)
Proof
  strip_tac >> Induct >-
    (simp[og_prefix_def] >> rw[] >> Cases_on `oi_load host joined facts pc pc n rest` >> simp[]) >>
  rpt gen_tac >> PairCases_on `h` >>
  Cases_on `pc = site /\ h1 = reply` >> simp[og_prefix_def] >>
  Cases_on `ALOOKUP facts h0 = SOME (h1,h2)` >> simp[] >>
  Cases_on `oi_advance host pc h0 h1` >> simp[] >> strip_tac >>
  `oi_advance joined pc h0 h1 = SOME x` by
    (fs[og_redirect_law_def] >> metis_tac[]) >>
  `x < LENGTH host` by metis_tac[oi_advance_bound] >>
  first_x_assum (qspecl_then [`x`,`m`,`SUC n`] mp_tac) >>
  simp[oi_load_def,ADD_CLAUSES] >>
  Cases_on `oi_load host joined facts m m (SUC (n + LENGTH t)) rest` >> simp[]
QED

Theorem og_prefix_replayed:
  oi_image_ok host start /\ og_redirect_law host joined site reply dest /\
  pc < LENGTH host /\ og_prefix host site reply facts pc pre = SOME m ==>
  oi_load host joined facts pc pc n pre = (OILoaded m m,pre)
Proof
  strip_tac >>
  mp_tac (Q.INST [`rest` |-> `[]`] og_archive_splice) >>
  disch_then drule_all >> disch_then (qspec_then `n` mp_tac) >>
  simp[oi_load_def]
QED

Theorem og_first_dispatch:
  oi_image_ok host start /\ oi_image_ok joined start /\ ALL_DISTINCT (MAP FST facts) /\
  og_redirect_law host joined site reply dest /\ site < LENGTH host /\
  og_prefix host site reply facts start pre = SOME site /\
  oi_advance host site q reply = SOME oldpc /\ ALOOKUP facts q = SOME (reply,b) ==>
  oi_run host joined start (pre ++ [(q,reply,b)]) facts grants fuel =
  oi_drive joined facts grants fuel dest (pre ++ [(q,reply,b)])
Proof
  strip_tac >>
  `start < LENGTH host` by fs[oi_image_ok_def] >>
  `oi_advance joined site q reply = SOME dest` by
    (fs[og_redirect_law_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`rest` |-> `[(q,reply,b)]`] og_archive_splice) >>
  disch_then drule_all >> disch_then (qspec_then `0` mp_tac) >>
  simp[oi_run_def,oi_load_def]
QED


Theorem og_installed_dispatch:
  og_install host start site reply donor entry = SOME joined /\
  ALL_DISTINCT (MAP FST facts) /\
  og_prefix host site reply facts start pre = SOME site /\
  oi_advance host site q reply = SOME oldpc /\ ALOOKUP facts q = SOME (reply,b) ==>
  oi_run host joined start (pre ++ [(q,reply,b)]) facts grants fuel =
  ((og_out (LENGTH host)) ## I) (oi_drive donor facts grants fuel entry (pre ++ [(q,reply,b)]))
Proof
  strip_tac >>
  `oi_image_ok joined start` by metis_tac[og_install_ok] >>
  fs[og_install_exact] >> gvs[] >>
  `site < LENGTH host` by metis_tac[oi_fetch_defined,IS_SOME_DEF] >>
  `og_redirect_law host (og_table host site reply donor entry) site reply (LENGTH host + entry)`
    by simp[og_redirect_law_def,og_host_dispatch] >>
  `oi_run host (og_table host site reply donor entry) start (pre ++ [(q,reply,b)]) facts grants fuel =
   oi_drive (og_table host site reply donor entry) facts grants fuel (LENGTH host + entry) (pre ++ [(q,reply,b)])`
    by metis_tac[og_first_dispatch] >>
  asm_rewrite_tac[] >> irule og_shift_drive >> simp[og_fetch_donor]
QED


Theorem og_first_recheck:
  oi_image_ok host start /\ oi_image_ok joined start /\ ALL_DISTINCT (MAP FST facts) /\
  og_redirect_law host joined site reply dest /\ site < LENGTH host /\
  og_prefix host site reply facts start pre = SOME site /\
  oi_advance host site q reply = SOME oldpc ==>
  oi_run host joined start (pre ++ [(q,reply,b)]) facts grants fuel =
    if ALOOKUP facts q = SOME (reply,b)
    then oi_drive joined facts grants fuel dest (pre ++ [(q,reply,b)])
    else (OIStale (LENGTH pre),pre)
Proof
  strip_tac >> Cases_on `ALOOKUP facts q = SOME (reply,b)` >>
  simp[] >- metis_tac[og_first_dispatch] >>
  `start < LENGTH host` by fs[oi_image_ok_def] >>
  `oi_advance joined site q reply = SOME dest` by
    (fs[og_redirect_law_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`rest` |-> `[(q,reply,b)]`] og_archive_splice) >>
  disch_then drule_all >> disch_then (qspec_then `0` mp_tac) >>
  simp[oi_run_def,oi_load_def]
QED

Definition og_reroute_def:
  og_reroute site reply dest pc (OIAt out) = OIAt out /\
  og_reroute site reply dest pc (OIMove u q a b) =
    OIMove (if pc = site /\ a = reply then dest else u) q a b
End

(* The first consumed matching answer is the handoff. In particular,
   parking at its question and yielding before its move do not hand off. *)
Definition og_cross_def:
  og_cross host site reply facts grants 0 pc tape = NONE /\
  og_cross host site reply facts grants (SUC n) pc tape =
    case oi_step host facts grants pc tape of
      OIAt out => NONE
    | OIMove u q a b =>
        let kept = tape ++ [(q,a,b)] in
        if pc = site /\ a = reply then SOME (n,kept)
        else og_cross host site reply facts grants n u kept
End

Theorem og_online_split:
  (!pc t. live pc ==>
    oi_step joined facts grants pc t =
    og_reroute site reply dest pc (oi_step host facts grants pc t)) /\
  (!pc t u q a b. live pc /\ oi_step host facts grants pc t = OIMove u q a b ==> live u) ==>
  !fuel pc tape. live pc ==>
    oi_drive joined facts grants fuel pc tape =
      case og_cross host site reply facts grants fuel pc tape of
        NONE => oi_drive host facts grants fuel pc tape
      | SOME (n,kept) => oi_drive joined facts grants n dest kept
Proof
  strip_tac >> Induct >> rpt gen_tac >> strip_tac >>
  `oi_step joined facts grants pc tape =
    og_reroute site reply dest pc (oi_step host facts grants pc tape)`
     by metis_tac[] >>
  asm_rewrite_tac[oi_drive_def,og_cross_def,LET_THM] >>
  Cases_on `oi_step host facts grants pc tape` >>
  simp[og_reroute_def] >> rw[] >> metis_tac[]
QED


Theorem og_installed_recheck:
  og_install host start site reply donor entry = SOME joined /\
  ALL_DISTINCT (MAP FST facts) /\
  og_prefix host site reply facts start pre = SOME site /\
  oi_advance host site q reply = SOME oldpc ==>
  oi_run host joined start (pre ++ [(q,reply,b)]) facts grants fuel =
    if ALOOKUP facts q = SOME (reply,b) then
      ((og_out (LENGTH host)) ## I) (oi_drive donor facts grants fuel entry (pre ++ [(q,reply,b)]))
    else (OIStale (LENGTH pre),pre)
Proof
  strip_tac >> Cases_on `ALOOKUP facts q = SOME (reply,b)` >> simp[]
  >- metis_tac[og_installed_dispatch] >>
  `oi_image_ok joined start` by metis_tac[og_install_ok] >>
  fs[og_install_exact] >> gvs[] >>
  `site < LENGTH host` by metis_tac[oi_fetch_defined,IS_SOME_DEF] >>
  `og_redirect_law host (og_table host site reply donor entry) site reply (LENGTH host + entry)`
    by simp[og_redirect_law_def,og_host_dispatch] >>
  drule_all og_first_recheck >> simp[]
QED

Theorem og_table_step:
  pc < LENGTH host ==>
  oi_step (og_table host site reply donor entry) facts grants pc tape =
  og_reroute site reply (LENGTH host + entry) pc (oi_step host facts grants pc tape)
Proof
  strip_tac >> simp[oi_step_def,og_fetch_host] >>
  Cases_on `oi_fetch host pc` >> Cases_on `pc=site` >> gvs[og_reroute_def] >>
  Cases_on `x` >> simp[og_redirect_def,og_reroute_def] >>
  BasicProvers.every_case_tac >> gvs[og_reroute_def,og_cases_dispatch]
QED

Triviality og_move_advance:
  oi_step host facts grants pc tape = OIMove u q a b ==> oi_advance host pc q a = SOME u
Proof
  simp[oi_step_def,oi_advance_def] >>
  Cases_on `oi_fetch host pc` >> simp[] >>
  Cases_on `x` >> simp[] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED


Theorem og_host_closed:
  oi_image_ok host start ==> !pc t u q a b. pc < LENGTH host /\
    oi_step host facts grants pc t = OIMove u q a b ==> u < LENGTH host
Proof
  rpt strip_tac >> imp_res_tac og_move_advance >> metis_tac[oi_advance_bound]
QED

Theorem og_online_graft:
  oi_image_ok host start /\ pc < LENGTH host ==>
  oi_drive (og_table host site reply donor entry) facts grants fuel pc tape =
    case og_cross host site reply facts grants fuel pc tape of
      NONE => oi_drive host facts grants fuel pc tape
    | SOME (n,kept) => ((og_out (LENGTH host)) ## I)
                          (oi_drive donor facts grants n entry kept)
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [
    `live` |-> `λp. p < LENGTH (host:oi_ins list)`,
    `joined` |-> `og_table host site reply donor entry`,
    `dest` |-> `LENGTH (host:oi_ins list)+entry`] og_online_split)) >>
  impl_tac >- (conj_tac >- metis_tac[og_table_step] >> metis_tac[og_host_closed]) >>
  disch_then (qspecl_then [`fuel`,`pc`,`tape`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  Cases_on `og_cross host site reply facts grants fuel pc tape` >> simp[] >>
  Cases_on `x` >> simp[] >>
  `!p. oi_fetch (og_table host site reply donor entry) (LENGTH host+p) =
        OPTION_MAP (og_shift (LENGTH host)) (oi_fetch donor p)` by simp[og_fetch_donor] >>
  `entry + LENGTH host = LENGTH host + entry` by decide_tac >>
  metis_tac[og_shift_drive]
QED
