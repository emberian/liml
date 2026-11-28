Theory interactionFoliationCapacity
Ancestors interactionFoliationProbe list pred_set option pair

(* A camera can sample one port per fiber while its controllers can
   independently settle each of those fibers. A report can compress this
   to a set of closed fibers; any finite table serving that camera has a
   different reachable control for every subset. *)
Definition ifc_addresses_def:
  ifc_addresses grades grade live inputs visible fire see <=>
    !k. k IN grades ==>
      inputs (fire k) /\ live (fire k) /\ grade (fire k) = k /\
      visible (see k) /\ live (see k) /\ grade (see k) = k
End

Theorem ifc_read_mask:
  ifc_addresses grades g live inputs visible fire see /\
  set ks SUBSET grades /\ k IN grades ==>
    (ifp_run g live (MAP fire ks) (see k) <=> ~MEM k ks)
Proof
  simp[ifc_addresses_def,ifp_available_after,MEM_MAP,SUBSET_DEF] >> metis_tac[]
QED

Definition ifc_tape_def:
  ifc_tape fire chosen = MAP fire (SET_TO_LIST chosen)
End

Theorem ifc_realize_mask:
  ifc_addresses grades g live inputs visible fire see /\
  FINITE grades /\ chosen SUBSET grades ==>
    EVERY inputs (ifc_tape fire chosen) /\
    (!k. k IN grades ==> (ifp_run g live (ifc_tape fire chosen) (see k) <=> k NOTIN chosen))
Proof
  strip_tac >> `FINITE chosen` by metis_tac[SUBSET_FINITE] >>
  simp[ifc_tape_def,EVERY_MEM,MEM_MAP] >>
  `set (SET_TO_LIST chosen) SUBSET grades` by (fs[SUBSET_DEF] >> metis_tac[MEM_SET_TO_LIST]) >>
  metis_tac[ifc_read_mask,ifc_addresses_def,SUBSET_DEF,MEM_SET_TO_LIST]
QED

(* The encoder is arbitrary and may use the whole history. The hypothesis
   on read asks it to answer only one visible offer bit, with no grade IDs. *)
Theorem ifc_table_lower_bound:
  ifc_addresses grades g live inputs visible fire see /\ FINITE grades /\ FINITE controls /\
  (!word. EVERY inputs word ==> encode word IN controls /\
    !v. visible v ==> (read (encode word) v <=> ifp_run g live word v)) ==>
    2 ** CARD grades <= CARD controls
Proof
  strip_tac >>
  `!s. s SUBSET grades ==> EVERY inputs (ifc_tape fire s) /\
     (!k. k IN grades ==> (read (encode (ifc_tape fire s)) (see k) <=> k NOTIN s))` by
    (gen_tac >> strip_tac >>
     `EVERY inputs (ifc_tape fire s) /\
       (!k. k IN grades ==> (ifp_run g live (ifc_tape fire s) (see k) <=> k NOTIN s))`
       by (irule ifc_realize_mask >> simp[] >> metis_tac[]) >>
     fs[ifc_addresses_def] >> metis_tac[]) >>
  `INJ (λs. encode (ifc_tape fire s)) (POW grades) controls` by
    (rw[INJ_DEF,IN_POW] >> fs[IN_POW] >> rw[EXTENSION] >> metis_tac[SUBSET_DEF]) >>
  metis_tac[INJ_CARD,CARD_POW]
QED
