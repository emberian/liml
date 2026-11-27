Theory dynamicCell
Ancestors
  dynamicReindex higherTransport combin

(* A chart supplies three actions at once. Worlds, data and proof tokens
   may have different presentations. A generator is admitted here only
   after its forward and reverse action commute with *each* primitive. *)
Definition chart_signature_def:
  chart_signature dom cod wu wd vu vd eu ed engine <=>
    !g. handler_map (wu g) (vu g) (eu g) (engine (dom g)) (engine (cod g)) /\
        handler_map (wd g) (vd g) (ed g) (engine (cod g)) (engine (dom g))
End

Theorem identity_handler_map:
  handler_map I I I H H
Proof
  rw[handler_map_def] >> Cases_on `H s c a` >> Cases_on `r` >>
  simp[dmap_response_def]
QED

Theorem hact_functions[local]:
  (hact up down b (HId x) = I) /\
  (hact up down F (HEdge e) = up e) /\
  (hact up down T (HEdge e) = down e) /\
  (hact up down b (HInv p) = hact up down (~b) p) /\
  (hact up down F (HSeq p q) = hact up down F q o hact up down F p) /\
  (hact up down T (HSeq p q) = hact up down T p o hact up down T q)
Proof
  simp[FUN_EQ_THM,hact_def]
QED

Theorem chart_path_natural:
  !p b. chart_signature dom cod wu wd vu vd eu ed engine /\ hpath_ok dom cod p ==>
    handler_map (hact wu wd b p) (hact vu vd b p) (hact eu ed b p)
      (engine (hend dom cod b p)) (engine (hend dom cod (~b) p))
Proof
  Induct
  >- simp[hact_functions,hend_def,identity_handler_map]
  >- (Cases_on `b` >> simp[hact_functions,hend_def,chart_signature_def])
  >- (Cases_on `b` >> fs[hact_functions,hend_def,hpath_ok_def,FORALL_BOOL])
  >> rpt gen_tac >> simp[hpath_ok_def,hcod_def,hdom_def] >> strip_tac >>
  Cases_on `b` >> simp[hact_functions,hend_def] >>
  irule compose_handler_maps >> fs[FORALL_BOOL] >> metis_tac[]
QED

Theorem program_along_chart_path:
  chart_signature dom cod wu wd vu vd eu ed engine /\ hpath_ok dom cod p ==>
   dexec (engine (hcod dom cod p)) (dmap_prog (hact vu vd F p) a)
    (MAP (hact vu vd F p) env) (hact wu wd F p s) =
   MAP (dmap_run (hact wu wd F p) (hact vu vd F p) (hact eu ed F p))
    (dexec (engine (hdom dom cod p)) a env s)
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [GSYM hdom_def,GSYM hcod_def]
               (Q.SPECL [`p`,`F`] chart_path_natural)) >>
  strip_tac >> drule exec_reindexed >> metis_tac[]
QED

(* The existing higher theory admits fibers inside a carrier. For unrestricted
   dynamic programs all literal values and certificate tags can occur, so the
   specialization here requires the whole value/token carrier at a chart. *)
Definition coherent_carrier_def:
  coherent_carrier dom cod l r permitted up down <=>
    hframe (λi x. T) dom cod up down /\
    !g. permitted g ==> haligned (λi x. T) dom cod up down (l g) (r g)
End
Theorem cell_actions_equal:
  coherent_carrier dom cod l r permitted up down /\ hcell_ok dom cod l r permitted c ==>
   hact up down F (hface dom cod l r F c) = hact up down F (hface dom cod l r T c)
Proof
  strip_tac >> fs[coherent_carrier_def,FUN_EQ_THM] >>
  drule_all hcell_sound >> simp[haligned_def]
QED

Theorem dynamic_cell_respects_receipts:
  hcell_ok dom cod l r permitted c /\
  coherent_carrier dom cod l r permitted wu wd /\
  coherent_carrier dom cod l r permitted vu vd /\
  coherent_carrier dom cod l r permitted eu ed ==>
  let left = hface dom cod l r F c ; right = hface dom cod l r T c in
    dmap_prog (hact vu vd F left) p = dmap_prog (hact vu vd F right) p /\
    MAP (dmap_run (hact wu wd F left) (hact vu vd F left) (hact eu ed F left))
      (dexec H p env w) =
    MAP (dmap_run (hact wu wd F right) (hact vu vd F right) (hact eu ed F right))
      (dexec H p env w)
Proof
  simp[LET_THM] >> metis_tac[cell_actions_equal]
QED

Definition port_swap_def:
  port_swap n = if n = 1 then 2n else if n = 2 then 1 else n
End
Definition port_engine_def:
  port_engine (s:unit) c n = (s,Granted n n)
End
Theorem port_relabel_handler:
  handler_map I port_swap port_swap port_engine port_engine
Proof
  rw[handler_map_def,port_engine_def,dmap_response_def,port_swap_def] >> gvs[]
QED

(* One chart, one invertible loop. It moves value 1 to 2, along with the
   receipt consumed on the ensuing write. A proof for literal port 1 and
   its concrete signed token cannot be silently reused at literal port 2. *)
Theorem port_loop_changes_resident:
  let loop = HEdge (); up = (λg:unit. port_swap) in
  let p = DBind (DCall DAwait (DLit 1)) (DCall DRegraft (DVar 0)) in
   chart_signature (λg:unit. ()) (λg:unit. ())
      (λg. I) (λg. I) up up up up (λi. port_engine) /\
   dexec port_engine p [] () =
     [([Performed DAwait 1 (Granted 1 1);Performed DRegraft 1 (Granted 1 1)],(),Returned 1)] /\
   dexec port_engine (dmap_prog (hact up up F loop) p) [] () =
     [([Performed DAwait 2 (Granted 2 2);Performed DRegraft 2 (Granted 2 2)],(),Returned 2)]
Proof
  simp[LET_THM,chart_signature_def,port_relabel_handler] >> EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicCell");
