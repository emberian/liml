Theory fiberQuantifier
Ancestors scopedObservationMethods scopedObservationImage finiteObservationOrder list option pair arithmetic pred_set

(* The tree is a finite specialization at the occurrence table certified
   by the receiving mount. Its row guard keeps the optional payload.
   No reply to a row request and the reply (false,0) are distinct. *)
Datatype: fq_event = FQRow som_selector num | FQProperty num
End
Datatype: fq_out = FQValue bool | FQPark fq_event | FQMismatch fq_event
End
Datatype:
  fq_tree = FQReturn bool | FQObserve som_selector num (num option) fq_tree |
            FQTest num fq_tree fq_tree
End
Definition fq_push_def:
  fq_push e (trace,out) = (e::trace,out)
End
Definition fq_exec_def:
  fq_exec ok read prop (FQReturn b) = ([],FQValue b) /\
  (fq_exec ok read prop (FQObserve side k expected next) =
    let e = FQRow side k in
    if ~ok e then ([e],FQPark e)
    else if read side k = expected then fq_push e (fq_exec ok read prop next)
    else ([e],FQMismatch e)) /\
  fq_exec ok read prop (FQTest x yes no) =
    let e = FQProperty x in
    if ~ok e then ([e],FQPark e)
    else fq_push e (if prop x then fq_exec ok read prop yes else fq_exec ok read prop no)
End
Definition fq_limit_def:
  fq_limit ok [] out = ([],out) /\
  fq_limit ok (e::es) out =
    if ok e then fq_push e (fq_limit ok es out) else ([e],FQPark e)
End
Triviality fq_push_pair:
  fq_push e v = (e::FST v,SND v)
Proof Cases_on `v` >> simp[fq_push_def]
QED
Theorem fq_exact_demands:
  !tree. fq_exec ok read prop tree =
    let full = fq_exec (K T) read prop tree in fq_limit ok (FST full) (SND full)
Proof
  Induct >> simp[fq_exec_def,fq_limit_def,LET_THM] >> rpt gen_tac
  >- (Cases_on `ok (FQRow s n)` >> Cases_on `read s n = o'` >> simp[fq_push_pair,fq_limit_def]) >>
  Cases_on `ok (FQProperty n)` >> Cases_on `prop n` >> simp[fq_push_pair,fq_limit_def]
QED
Theorem fq_limit_value:
  !events ok b. (SND (fq_limit ok events (FQValue b)) = FQValue c <=>
                  EVERY ok events /\ b = c)
Proof Induct >> simp[fq_limit_def] >> rw[fq_push_pair]
QED
Theorem fq_first_park:
  !paid. EVERY ok paid /\ ~ok e ==>
    fq_limit ok (paid ++ e::later) out = (paid ++ [e],FQPark e)
Proof Induct >> simp[fq_limit_def,fq_push_pair]
QED

(* The absorbing Boolean stops the walk (false for all, true for some).
   Terminal replies go to either caller-supplied continuation. *)
Definition fq_walk_def:
  fq_walk absorb view i [] yes no = FQObserve view i NONE no /\
  fq_walk absorb view i (x::xs) yes no =
    let tail = fq_walk absorb view (SUC i) xs yes no in
    FQObserve view i (SOME x) (if absorb then FQTest x yes tail else FQTest x tail yes)
End
Definition fq_fold_def:
  fq_fold absorb view xs = fq_walk absorb view 0 xs (FQReturn absorb) (FQReturn (~absorb))
End
Definition fq_port_def:
  fq_port absorb old new added lost =
    fq_walk absorb SomBefore 0 old
      (FQObserve SomLost 0 (oEL 0 lost)
        (if lost = [] then FQReturn absorb else fq_fold absorb SomAfter new))
      (fq_fold absorb SomAdded added)
End
Definition fq_direct_def:
  fq_direct absorb new = fq_fold absorb SomAfter new
End
Definition fq_hits_def:
  fq_hits absorb prop xs = EXISTS (λx. prop x = absorb) xs
End
Definition fq_value_def:
  fq_value absorb prop xs = if fq_hits absorb prop xs then absorb else ~absorb
End
Definition fq_scans_def:
  fq_scans absorb prop side i [] = [FQRow side i] /\
  fq_scans absorb prop side i (x::xs) =
    FQRow side i :: FQProperty x ::
      (if prop x = absorb then [] else fq_scans absorb prop side (SUC i) xs)
End
Definition fq_rows_def:
  fq_rows read side i xs <=> !j. read side (i+j) = oEL j xs
End
Triviality fq_rows_nil:
  fq_rows read side i [] ==> read side i = NONE
Proof rw[fq_rows_def] >> first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def]
QED
Triviality fq_rows_cons:
  fq_rows read side i (x::xs) ==> read side i = SOME x /\ fq_rows read side (SUC i) xs
Proof
  rw[fq_rows_def]
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
  first_x_assum (qspec_then `SUC j` mp_tac) >> simp[oEL_def,ADD_CLAUSES]
QED
Theorem fq_walk_run:
  !xs i. fq_rows read side i xs ==>
    fq_exec (K T) read prop (fq_walk absorb side i xs yes no) =
      let tail = fq_exec (K T) read prop (if fq_hits absorb prop xs then yes else no) in
      (fq_scans absorb prop side i xs ++ FST tail,SND tail)
Proof
  Induct >> rpt strip_tac
  >- (drule fq_rows_nil >> simp[fq_walk_def,fq_scans_def,fq_hits_def,fq_exec_def,LET_THM,fq_push_pair]) >>
  drule fq_rows_cons >> strip_tac >>
  first_x_assum (qspec_then `SUC i` mp_tac) >>
  Cases_on `absorb` >> Cases_on `prop h` >>
  simp[fq_walk_def,fq_scans_def,fq_hits_def,fq_exec_def,LET_THM,fq_push_pair]
QED
Theorem fq_fold_run:
  fq_rows read side 0 xs ==>
  fq_exec (K T) read prop (fq_fold a side xs) =
    (fq_scans a prop side 0 xs,FQValue (fq_value a prop xs))
Proof
  strip_tac >> simp[fq_fold_def,fq_walk_run,LET_THM,fq_value_def] >>
  Cases_on `fq_hits a prop xs` >> simp[fq_exec_def]
QED
Definition fq_mount_def:
  fq_mount read old new added lost <=>
    fq_rows read SomBefore 0 old /\ fq_rows read SomAfter 0 new /\
    fq_rows read SomAdded 0 added /\ fq_rows read SomLost 0 lost /\
    set added = set new DIFF set old /\ set lost = set old DIFF set new
End
Theorem fq_published_mount:
  soi_compare f xs g ys = SOME (left,right,added,lost) ==>
  fq_mount (λs i. oEL i (som_rows left right added lost s)) (MAP SND left) (MAP SND right) added lost
Proof simp[soi_compare_exact,fq_mount_def,fq_rows_def,som_rows_def,soi_unseen_set,observerRefoliationTheory.oro_new_def]
QED
Triviality fq_mount_value:
  fq_mount read old new added lost ==>
  (if fq_hits a prop old then (if lost=[] then a else fq_value a prop new)
   else fq_value a prop added) = fq_value a prop new
Proof
  simp[fq_mount_def,fq_hits_def,fq_value_def,EXISTS_MEM] >> rpt strip_tac >>
  Cases_on `?x. prop x = a /\ MEM x old` >> simp[] >>
  Cases_on `lost = []` >> fs[EXTENSION] >> metis_tac[MEMBER_NOT_EMPTY]
QED
Definition fq_demands_def:
  fq_demands a prop old new added lost =
    fq_scans a prop SomBefore 0 old ++
    if fq_hits a prop old then FQRow SomLost 0 ::
      (if lost = [] then [] else fq_scans a prop SomAfter 0 new)
    else fq_scans a prop SomAdded 0 added
End
Theorem fq_port_run:
  fq_mount read old new added lost ==>
  fq_exec (K T) read prop (fq_port a old new added lost) =
    (fq_demands a prop old new added lost,FQValue (fq_value a prop new))
Proof
  strip_tac >>
  `(if fq_hits a prop old then (if lost=[] then a else fq_value a prop new)
    else fq_value a prop added) = fq_value a prop new` by metis_tac[fq_mount_value] >>
  fs[fq_mount_def] >>
  `read SomLost 0 = oEL 0 lost` by fs[fq_rows_def] >>
  Cases_on `fq_hits a prop old` >> Cases_on `lost = []` >>
  simp[fq_port_def,fq_demands_def,fq_walk_run,fq_fold_run,LET_THM,fq_exec_def,fq_push_pair] >> gvs[]
QED
Theorem fq_port_partial:
  fq_mount read old new added lost ==> !ok.
  fq_exec ok read prop (fq_port a old new added lost) =
    fq_limit ok (fq_demands a prop old new added lost) (FQValue (fq_value a prop new))
Proof strip_tac >> gen_tac >> once_rewrite_tac[fq_exact_demands] >> simp[LET_THM,fq_port_run]
QED
Theorem fq_port_returns:
  fq_mount read old new added lost ==>
  (SND (fq_exec ok read prop (fq_port a old new added lost)) = FQValue b <=>
   EVERY ok (fq_demands a prop old new added lost) /\ fq_value a prop new = b)
Proof simp[fq_port_partial,fq_limit_value]
QED
Theorem fq_direct_partial:
  fq_mount read old new added lost ==>
  fq_exec ok read prop (fq_direct a new) =
    fq_limit ok (fq_scans a prop SomAfter 0 new) (FQValue (fq_value a prop new))
Proof strip_tac >> once_rewrite_tac[fq_exact_demands] >> fs[fq_mount_def,fq_direct_def,fq_fold_run,LET_THM]
QED
