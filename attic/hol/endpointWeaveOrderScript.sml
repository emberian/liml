Theory endpointWeaveOrder
Ancestors endpointForkScheduler endpointObservation endpointCustody list arithmetic
          pred_set option pair

(* Checking one head uses only a finite scan of the other pending items. *)
Definition ew_ready_def:
  ew_ready (EOPeek k n) ys = T /\
  ew_ready (EOConsume t) ys = ~MEM t.ec_endpoint (MAP eo_key ys)
End

Theorem ew_ready_room:
  ew_ready h ys <=> ef_room h ys
Proof Cases_on `h` >> simp[ew_ready_def,ef_room_def,eo_access_def]
QED

(* A choice consumes exactly one item. When both heads are eligible, the
   left item is chosen. Once one side is exhausted its suffix can run whole. *)
Definition ew_greedy_def:
  ew_greedy [] ys = SOME (REPLICATE (LENGTH ys) F) /\
  ew_greedy (h::xs) [] = SOME (REPLICATE (SUC (LENGTH xs)) T) /\
  ew_greedy (h::xs) (k::ys) =
    if ew_ready h (k::ys) then OPTION_MAP (CONS T) (ew_greedy xs (k::ys))
    else if ew_ready k (h::xs) then OPTION_MAP (CONS F) (ew_greedy (h::xs) ys)
    else NONE
Termination
  WF_REL_TAC `measure (λ(xs,ys). LENGTH xs + LENGTH ys)` >> simp[]
End

(* A safe witness using this head later can be restricted to the two
   tails after taking the head first. All skipped opposite actions then
   see a smaller pending access set. Their original order is retained. *)
Definition ew_drop_def:
  ew_drop side [] = [] /\
  ew_drop side (b::bs) = if b = side then bs else b::ew_drop side bs
End

Triviality ew_tail_room:
  ef_room k (h::xs) ==> ef_room k xs
Proof simp[ef_room_def,eo_access_cons,DISJOINT_SYM]
QED

Theorem ew_drop_left:
  !s xs ys h. ef_safe s (h::xs) ys ==> ef_safe (ew_drop T s) xs ys
Proof
  Induct >- simp[ef_safe_def] >> qx_gen_tac `b` >> Cases_on `b` >>
  simp[ew_drop_def,ef_safe_def] >>
  rpt gen_tac >> Cases_on `ys` >> simp[ef_safe_def] >> metis_tac[ew_tail_room]
QED

Theorem ew_drop_right:
  !s xs ys h. ef_safe s xs (h::ys) ==> ef_safe (ew_drop F s) xs ys
Proof
  Induct >- simp[ef_safe_def] >> qx_gen_tac `b` >> Cases_on `b` >>
  simp[ew_drop_def,ef_safe_def] >>
  rpt gen_tac >> Cases_on `xs` >> simp[ef_safe_def] >> metis_tac[ew_tail_room]
QED

Triviality ew_single:
  (!xs. ef_safe (REPLICATE (LENGTH xs) T) xs []) /\
  (!ys. ef_safe (REPLICATE (LENGTH ys) F) [] ys)
Proof conj_tac >> Induct >> simp[ef_safe_def,ef_room_def]
QED

Theorem ew_greedy_sound:
  !xs ys s. ew_greedy xs ys = SOME s ==> ef_safe s xs ys
Proof
  recInduct ew_greedy_ind >> rpt conj_tac
  >- simp[ew_greedy_def,ew_single]
  >- simp[ew_greedy_def,ef_safe_def,ef_room_def,ew_single] >>
  rpt gen_tac >> strip_tac >> Cases_on `ew_ready h (k::ys)` >>
  Cases_on `ew_ready k (h::xs)` >> fs[Once ew_greedy_def] >>
  rw[] >> simp[ef_safe_def,GSYM ew_ready_room]
QED

Triviality ew_head_available:
  !s. ef_safe s (h::xs) (k::ys) ==> ew_ready h (k::ys) \/ ew_ready k (h::xs)
Proof gen_tac >> Cases_on `s` >> simp[ef_safe_def,ew_ready_room] >>
  Cases_on `h'` >> simp[]
QED

Triviality ew_greedy_finds:
  !xs ys. (?s. ef_safe s xs ys) ==> IS_SOME (ew_greedy xs ys)
Proof
  recInduct ew_greedy_ind >> rpt conj_tac
  >- simp[ew_greedy_def] >- simp[ew_greedy_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `ew_ready h (k::ys)` >> Cases_on `ew_ready k (h::xs)` >>
  fs[Once ew_greedy_def,IS_SOME_MAP]
  >- metis_tac[ew_drop_left] >- metis_tac[ew_drop_left]
  >- metis_tac[ew_drop_right] >> metis_tac[ew_head_available]
QED

Theorem ew_greedy_complete:
  (?s. ef_safe s xs ys) <=> IS_SOME (ew_greedy xs ys)
Proof metis_tac[ew_greedy_finds,ew_greedy_sound,IS_SOME_EXISTS]
QED

Theorem ew_greedy_none:
  ew_greedy xs ys = NONE <=> !s. ~ef_safe s xs ys
Proof metis_tac[ew_greedy_complete,NOT_IS_SOME_EQ_NONE]
QED

Theorem ew_selected_executes:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  ew_greedy xs ys = SOME s ==>
  ?zs final. ef_weave s xs ys = SOME zs /\ eo_run live delta zs b = SOME final
Proof metis_tac[ew_greedy_sound,ef_safe_operational]
QED

Theorem ew_greedy_operational:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right ==>
  (IS_SOME (ew_greedy xs ys) <=>
   ?s zs final. ef_weave s xs ys = SOME zs /\ eo_run live delta zs b = SOME final)
Proof metis_tac[ew_greedy_complete,ef_safe_operational]
QED

(* A static obstruction consists of a pair of positions in the original
   logs. Their two writes contend directly or each needs the opposite
   suffix to release its key. No traversal or board appears in this witness. *)
Definition ew_cycle_def:
  ew_cycle xs ys <=>
    ?lp h ls rp k rs.
      xs = lp ++ h::ls /\ ys = rp ++ k::rs /\
      ~ew_ready h (k::rs) /\ ~ew_ready k (h::ls)
End

Theorem ew_blocked_keys:
  ~ew_ready h (k::rs) /\ ~ew_ready k (h::ls) <=>
    ?u v. h = EOConsume u /\ k = EOConsume v /\
          (u.ec_endpoint = v.ec_endpoint \/
           u.ec_endpoint IN eo_access rs /\ v.ec_endpoint IN eo_access ls)
Proof
  Cases_on `h` >> Cases_on `k` >> simp[ew_ready_def,eo_access_def] >> metis_tac[]
QED

Triviality ew_cycle_prepend:
  ew_cycle xs ys ==> ew_cycle (h::xs) ys /\ ew_cycle xs (k::ys)
Proof
  rw[ew_cycle_def] >> metis_tac[APPEND]
QED

Triviality ew_failed_cycle:
  !xs ys. ew_greedy xs ys = NONE ==> ew_cycle xs ys
Proof
  recInduct ew_greedy_ind >> rpt conj_tac
  >- simp[ew_greedy_def] >- simp[ew_greedy_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `ew_ready h (k::ys)` >> Cases_on `ew_ready k (h::xs)` >>
  fs[Once ew_greedy_def]
  >- metis_tac[ew_cycle_prepend] >- metis_tac[ew_cycle_prepend]
  >- metis_tac[ew_cycle_prepend] >>
  rw[ew_cycle_def] >> metis_tac[APPEND]
QED

Triviality ew_restrict_left:
  !lp s xs ys. ef_safe s (lp ++ xs) ys ==> ?r. ef_safe r xs ys
Proof Induct >> simp[] >> metis_tac[ew_drop_left]
QED

Triviality ew_restrict_right:
  !rp s xs ys. ef_safe s xs (rp ++ ys) ==> ?r. ef_safe r xs ys
Proof Induct >> simp[] >> metis_tac[ew_drop_right]
QED

Theorem ew_greedy_cycle:
  ew_greedy xs ys = NONE <=> ew_cycle xs ys
Proof
  eq_tac >- metis_tac[ew_failed_cycle] >>
  PURE_REWRITE_TAC[ew_cycle_def,ew_greedy_none] >> rpt strip_tac >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >> qpat_x_assum `ys = _` SUBST_ALL_TAC >>
  `?l. ef_safe l (h::ls) (rp ++ k::rs)` by metis_tac[ew_restrict_left] >>
  `?r. ef_safe r (h::ls) (k::rs)` by metis_tac[ew_restrict_right] >>
  metis_tac[ew_head_available]
QED
