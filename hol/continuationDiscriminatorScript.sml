Theory continuationDiscriminator
Ancestors alist list rich_list pred_set option pair arithmetic

(* On a fixed finite roster each point in the chart has its own dictionary.
   Repeated rows and equal observations at different rows occupy one slot.
   A number has meaning only together with its address and dictionary. *)
Definition cdi_values_def:
  cdi_values rows chart sigof here = nub (MAP sigof (FILTER (λr. chart r = here) rows))
End

Theorem cdi_member:
  MEM v (cdi_values rows chart sigof here) <=>
  ?r. MEM r rows /\ chart r = here /\ sigof r = v
Proof simp[cdi_values_def,MEM_nub,MEM_MAP,MEM_FILTER] >> metis_tac[]
QED

Theorem cdi_size:
  CARD (set (cdi_values rows chart sigof here)) = LENGTH (cdi_values rows chart sigof here)
Proof simp[cdi_values_def,ALL_DISTINCT_CARD_LIST_TO_SET]
QED

Theorem cdi_empty:
  cdi_values rows chart sigof here = [] <=> !r. MEM r rows ==> chart r <> here
Proof simp[NIL_NO_MEM,cdi_member] >> metis_tac[]
QED

(* The reserved upper bound decodes to NONE for an unknown signature. *)
Definition cdi_code_def:
  cdi_code rows chart sigof here v =
    let vs = cdi_values rows chart sigof here in
    case INDEX_OF v vs of NONE => LENGTH vs | SOME i => i
End

Definition cdi_decode_def:
  cdi_decode rows chart sigof here i =
    let vs = cdi_values rows chart sigof here in
    if i < LENGTH vs then SOME (EL i vs) else NONE
End

Theorem cdi_code_roundtrip:
  cdi_decode rows chart sigof here (cdi_code rows chart sigof here v) =
    if MEM v (cdi_values rows chart sigof here) then SOME v else NONE
Proof
  simp[cdi_decode_def,cdi_code_def] >> Cases_on `INDEX_OF v (cdi_values rows chart sigof here)` >>
  fs[INDEX_OF_eq_SOME,INDEX_OF_eq_NONE] >> metis_tac[MEM_EL]
QED

Theorem cdi_code_slot:
  i < LENGTH (cdi_values rows chart sigof here) ==>
  cdi_code rows chart sigof here (EL i (cdi_values rows chart sigof here)) = i
Proof
  strip_tac >>
  `ALL_DISTINCT (cdi_values rows chart sigof here)` by simp[cdi_values_def] >>
  simp[cdi_code_def,ALL_DISTINCT_INDEX_OF_EL]
QED

Definition cdi_label_def:
  cdi_label rows chart sigof r = cdi_code rows chart sigof (chart r) (sigof r)
End

Theorem cdi_reconstruction:
  MEM r rows ==>
  cdi_decode rows chart sigof (chart r) (cdi_label rows chart sigof r) = SOME (sigof r)
Proof simp[cdi_label_def,cdi_code_roundtrip,cdi_member] >> metis_tac[]
QED

Theorem cdi_refined_exact:
  MEM r rows /\ MEM t rows ==>
  ((chart r,cdi_label rows chart sigof r) = (chart t,cdi_label rows chart sigof t) <=>
   chart r = chart t /\ sigof r = sigof t)
Proof strip_tac >> simp[] >> eq_tac >> strip_tac >> simp[cdi_label_def] >>
  metis_tac[cdi_reconstruction,SOME_11]
QED

(* Every available number is realized at the given address. *)
Theorem cdi_exact_range:
  set (cdi_values rows chart (cdi_label rows chart sigof) here) =
  count (LENGTH (cdi_values rows chart sigof here))
Proof
  rw[EXTENSION,cdi_member,IN_COUNT] >> eq_tac
  >- (strip_tac >>
      `cdi_decode rows chart sigof here x = SOME (sigof r)` by metis_tac[cdi_reconstruction] >>
      fs[cdi_decode_def,AllCaseEqs()]) >>
  strip_tac >>
  `MEM (EL x (cdi_values rows chart sigof here)) (cdi_values rows chart sigof here)`
    by metis_tac[MEM_EL] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [cdi_member]) >>
  qexists_tac `r` >> simp[cdi_label_def,cdi_code_slot]
QED

Definition cdi_adequate_def:
  cdi_adequate rows chart sigof key <=>
    !r t. MEM r rows /\ MEM t rows /\ chart r = chart t /\ key r = key t ==> sigof r = sigof t
End

(* An adequate key may assign several IDs to one signature. Its table is
   still a sound decoder when more than one row carries the same ID. *)
Definition cdi_lookup_def:
  cdi_lookup rows chart sigof key here id =
    ALOOKUP (MAP (λr. (key r,sigof r)) (FILTER (λr. chart r = here) rows)) id
End

Theorem cdi_factor:
  cdi_adequate rows chart sigof key /\ MEM r rows ==>
  cdi_lookup rows chart sigof key (chart r) (key r) = SOME (sigof r)
Proof
  strip_tac >> simp[cdi_lookup_def] >>
  Cases_on `ALOOKUP (MAP (λt. (key t,sigof t)) (FILTER (λt. chart t = chart r) rows)) (key r)`
  >- (fs[ALOOKUP_FAILS,MEM_MAP,MEM_FILTER] >> metis_tac[]) >>
  drule ALOOKUP_MEM >> simp[MEM_MAP,MEM_FILTER] >>
  fs[cdi_adequate_def] >> metis_tac[]
QED

Theorem cdi_lower_bound:
  cdi_adequate rows chart sigof key ==>
  LENGTH (cdi_values rows chart sigof here) <= LENGTH (cdi_values rows chart key here)
Proof
  strip_tac >>
  `IMAGE (λi. THE (cdi_lookup rows chart sigof key here i))
     (set (cdi_values rows chart key here)) = set (cdi_values rows chart sigof here)` by
    (simp[EXTENSION,IN_IMAGE,cdi_member] >> metis_tac[cdi_factor,THE_DEF]) >>
  `CARD (IMAGE (λi. THE (cdi_lookup rows chart sigof key here i))
       (set (cdi_values rows chart key here))) <= CARD (set (cdi_values rows chart key here))`
    by (irule CARD_IMAGE >> simp[]) >>
  metis_tac[cdi_size]
QED

Theorem cdi_capacity:
  cdi_adequate rows chart sigof key /\ FINITE pool /\
  (!r. MEM r rows /\ chart r = here ==> key r IN pool) ==>
  LENGTH (cdi_values rows chart sigof here) <= CARD pool
Proof
  strip_tac >> `set (cdi_values rows chart key here) SUBSET pool`
    by (simp[SUBSET_DEF,cdi_member] >> metis_tac[]) >>
  metis_tac[cdi_lower_bound,cdi_size,CARD_SUBSET,LESS_EQ_TRANS]
QED

Theorem cdi_optimal:
  cdi_adequate rows chart sigof (cdi_label rows chart sigof) /\
  CARD (set (cdi_values rows chart (cdi_label rows chart sigof) here)) =
    LENGTH (cdi_values rows chart sigof here)
Proof simp[cdi_exact_range,cdi_adequate_def] >> metis_tac[cdi_refined_exact,PAIR_EQ]
QED

Theorem cdi_can_decode:
  cdi_adequate rows chart sigof key <=>
  ?readout. !r. MEM r rows ==> readout (chart r) (key r) = SOME (sigof r)
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `cdi_lookup rows chart sigof key` >> metis_tac[cdi_factor]) >>
  simp[cdi_adequate_def] >> metis_tac[SOME_11]
QED

(* A pool of exactly n numeric labels can serve this address precisely when
   the actual observations fit. Other addresses reuse the same numerals. *)
Theorem cdi_fits:
  (?key. cdi_adequate rows chart sigof key /\
         !r. MEM r rows /\ chart r = here ==> key r < n) <=>
  LENGTH (cdi_values rows chart sigof here) <= n
Proof
  eq_tac >> strip_tac
  >- (`FINITE (count n) /\ !r. MEM r rows /\ chart r = here ==> key r IN count n` by simp[] >>
      metis_tac[cdi_capacity,CARD_COUNT]) >>
  qexists_tac `cdi_label rows chart sigof` >> conj_tac
  >- metis_tac[cdi_optimal] >>
  rpt strip_tac >>
  `cdi_label rows chart sigof r IN set (cdi_values rows chart (cdi_label rows chart sigof) here)`
    by (simp[cdi_member] >> metis_tac[]) >>
  fs[cdi_exact_range] >> decide_tac
QED
