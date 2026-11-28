Theory openClockObservation
Ancestors
  openImage openImageReplay openImageExecution openClockView
  requestTransportLaws requestTransport frontierReplay rich_list list alist option pair arithmetic

(* These are observations of a future image execution from an already
   accepted PC. An owner validating an archive also sees the addressed
   historical events, and a writer separately consults the present grants. *)
Definition oco_word_def:
  oco_word (t : (num # num # bool) list) = MAP (λ(q,a,b). b) t
End

Definition oco_same_def:
  oco_same t u <=> oi_last t = oi_last u /\ oco_word t = oco_word u
End

Theorem oco_clock_exact:
  oi_clock t = oi_clock u <=> oco_word t = oco_word u
Proof simp[oi_clock_def,oco_word_def,rq_clock_faithful]
QED

Theorem oco_callback_clock:
  oi_last t = oi_last u ==>
  ((oi_eval bias gain clockGain t = oi_eval bias gain clockGain u) <=>
   clockGain = 0 \/ oco_word t = oco_word u)
Proof simp[oi_eval_def,oco_clock_exact]
QED

Theorem oco_terminal_basis:
  (!b g c. oi_eval b g c t = oi_eval b g c u) <=> oco_same t u
Proof
  eq_tac
  >- (strip_tac >> fs[oco_same_def] >>
      first_assum (qspecl_then [`0`,`1`,`0`] mp_tac) >>
      first_x_assum (qspecl_then [`0`,`0`,`1`] mp_tac) >>
      simp[oi_eval_def,oco_clock_exact]) >>
  simp[oco_same_def,oi_eval_def,GSYM oco_clock_exact]
QED

Theorem oco_extend:
  oco_same t u ==> oco_same (t ++ extra) (u ++ extra)
Proof
  simp[oco_same_def,oi_last_def,oco_word_def,FOLDL_APPEND,MAP_APPEND]
QED

Theorem oco_step:
  oco_same t u ==> oi_step code facts grants pc t = oi_step code facts grants pc u
Proof
  strip_tac >> fs[GSYM oco_terminal_basis,oi_step_def]
QED

(* The two old tapes remain literally present. Only the newly acquired
   suffix and the returned outcome must be equal. This includes later
   questions, a parked continuation, fuel exhaustion, writes and refusals. *)
Theorem oco_future_lockstep:
  !fuel pc t u. oco_same t u ==>
  ?out extra.
    oi_drive code facts grants fuel pc t = (out,t ++ extra) /\
    oi_drive code facts grants fuel pc u = (out,u ++ extra)
Proof
  rpt gen_tac >> strip_tac >>
  pure_rewrite_tac[oix_drive] >>
  Cases_on `af_walk (oix_machine code) (ALOOKUP facts) fuel pc` >>
  simp[LET_THM] >>
  `oi_step code facts grants r (t ++ q) = oi_step code facts grants r (u ++ q)`
    by (irule oco_step >> irule oco_extend >> first_assum ACCEPT_TAC) >>
  simp[oix_observe_def]
QED

Theorem oco_future_exact:
  (!code facts grants fuel pc. oi_image_ok code pc ==>
    FST (oi_drive code facts grants fuel pc t) = FST (oi_drive code facts grants fuel pc u))
  <=> oco_same t u
Proof
  eq_tac
  >- (strip_tac >> rw[GSYM oco_terminal_basis] >>
      first_x_assum (qspecl_then [`[OIStop b g c]`,`[]`,`[]`,`0`,`0`] mp_tac) >>
      simp[oi_drive_def,oi_step_def,oi_fetch_def,oi_image_ok_def,oi_node_ok_def]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[oco_future_lockstep,FST]
QED

Theorem oco_terminal_drive:
  (oi_fetch code pc = SOME (OIStop b g c) ==>
    oi_drive code facts grants fuel pc t = (OIValue pc (oi_eval b g c t),t)) /\
  (oi_fetch code pc = SOME (OIPut grant b g c) ==>
    oi_drive code facts grants fuel pc t =
      ((if MEM grant grants then OIWrote pc grant (oi_eval b g c t) else OIDenied pc grant),t))
Proof Cases_on `fuel` >> simp[oi_drive_def,oi_step_def] >> rw[]
QED

(* Two independently authored callbacks can compensate for different clock
   words. Their offsets at zero and slopes in the last numeric reply suffice.
   The marked tapes below carry arbitrary reply numerals at every position. *)
Definition oco_tape_def:
  oco_tape key a (word : bool list) = MAP (λb. (key:num,a:num,b)) word
End

Theorem oco_tape_word:
  !w. oco_word (oco_tape q a w) = w
Proof Induct >> fs[oco_word_def,oco_tape_def]
QED

Triviality oco_tape_last_aux:
  !w prev. FOLDL (λprev (q:num,a:num,b:bool). a) prev (oco_tape key a w) =
    if w = [] then prev else a
Proof
  Induct >> fs[oco_tape_def]
QED

Theorem oco_tape_value:
  oi_eval b g c (oco_tape key a w) =
    (b + c * rq_clock_code w) + (if w = [] then 0 else g) * a
Proof
  simp[oi_eval_def,oi_last_def,oco_tape_last_aux,oi_clock_def,GSYM oco_word_def,oco_tape_word] >>
  Cases_on `w=[]` >> simp[] >> decide_tac
QED

Triviality oco_affine_unique:
  (!i:num. x + g*i = y + h*i) <=> x = y /\ g = h
Proof
  eq_tac
  >- (strip_tac >>
      `x = y` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
      first_x_assum (qspec_then `1` mp_tac) >> simp[]) >>
  rw[]
QED

Theorem oco_compensation:
  (!a. oi_eval b g c (oco_tape q a p) = oi_eval d h e (oco_tape r a w)) <=>
  (b + c * rq_clock_code p = d + e * rq_clock_code w) /\
  (if p = [] then 0 else g) = (if w = [] then 0 else h)
Proof pure_rewrite_tac[oco_tape_value,oco_affine_unique] >> REFL_TAC
QED

Theorem oco_clock_compensation_witness:
  (!a. oi_eval 1 g 1 (oco_tape q a [T;F]) = oi_eval 0 g 1 (oco_tape r a [F;T])) /\
  (!a. oi_clock (oco_tape q a [T;F]) <> oi_clock (oco_tape r a [F;T]))
Proof
  simp[oco_tape_value,rq_clock_code_def,rq_bit_def,oco_clock_exact,oco_tape_word] >> decide_tac
QED

Definition oco_path_def:
  oco_path code pc ([]:(num # num) list) = SOME pc /\
  oco_path code pc ((q,a)::rest) = OPTION_BIND (oi_advance code pc q a) (λu. oco_path code u rest)
End

Theorem oco_control_erase:
  !t pc. oi_pc code pc t = oco_path code pc (MAP (λ(q,a,b). (q,a)) t)
Proof
  Induct >- simp[oi_pc_def,oco_path_def] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `oi_advance code pc h0 h1` >>
  simp[oi_pc_def,oco_path_def]
QED

Theorem oco_flag_independent_control:
  oi_pc code pc (pre ++ (q,a,b)::tail) = oi_pc code pc (pre ++ (q,a,b')::tail)
Proof simp[oco_control_erase,MAP_APPEND]
QED

(* The new view may hide the event entirely or map its clock mark while
   keeping the numerical reply. Both edits preserve the two program-counter
   traces under remarking, but replay stops exactly at the first bad mark.
   This statement concerns the actual load and owner verdict. *)
Theorem oco_view_mark_revokes:
  let facts = oc_record charts scope db in
  oi_image_ok old entry /\ oi_image_ok new entry /\ ALL_DISTINCT scope /\
  oe_prefix old new facts entry entry pre u v /\
  IS_SOME (oi_advance old u q a) /\ IS_SOME (oi_advance new v q a) /\
  (oc_cut charts db q = NONE \/ oc_cut charts db q = SOME (a,~b)) ==>
  oi_run old new entry (pre ++ (q,a,b)::tail) facts grants fuel = (OIStale (LENGTH pre),pre) /\
  oi_pc old entry (pre ++ (q,a,b)::tail) = oi_pc old entry (pre ++ (q,a,~b)::tail) /\
  oi_pc new entry (pre ++ (q,a,b)::tail) = oi_pc new entry (pre ++ (q,a,~b)::tail)
Proof
  simp[LET_THM,oco_flag_independent_control] >> strip_tac >>
  qabbrev_tac `facts = oc_record charts scope db` >>
  `ALOOKUP facts q <> SOME (a,b)` by
    (qunabbrev_tac `facts` >> Cases_on `MEM q scope` >> Cases_on `b` >> gvs[oc_record_lookup]) >>
  `~oe_changed old new u v q a` by fs[oe_changed_def,IS_SOME_EXISTS] >>
  `oi_load old new facts entry entry 0 (pre ++ (q,a,b)::tail) = (OIRevoked (LENGTH pre),pre)`
    by (simp[oe_first_revocation] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP FST facts)` by (qunabbrev_tac `facts` >> irule oc_record_distinct >> simp[]) >>
  simp[oi_run_def]
QED

(* Different methods can continue with different query addresses after
   precisely the same numeric observation. Current write authority, too,
   is supplied by the owner independently of these numerical fields. *)
Theorem oco_address_authority_separate:
  q <> r ==>
  oco_same [(q,a,b)] [(r,a,b)] /\
  oi_step [OIAsk q [] 0] [] grants 0 [(q,a,b)] = OIAt (OIParked 0 q) /\
  oi_step [OIAsk r [] 0] [] grants 0 [(r,a,b)] = OIAt (OIParked 0 r) /\
  oi_step [OIPut g i j k] facts [] 0 [(q,a,b)] = OIAt (OIDenied 0 g) /\
  oi_step [OIPut g i j k] facts [g] 0 [(q,a,b)] = OIAt (OIWrote 0 g (oi_eval i j k [(r,a,b)]))
Proof simp[oco_same_def,oco_word_def,oi_last_def,oi_step_def,oi_fetch_def,oi_eval_def,oi_clock_def,ALOOKUP_def]
QED
