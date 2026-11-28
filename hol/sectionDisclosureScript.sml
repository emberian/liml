Theory sectionDisclosure
Ancestors list rich_list alist option pair arithmetic

(* The roster is ordered by the receiver; neither the number nor the order
   of private source records is part of a row. Paths have sparse local keys. *)
Datatype:
  sd_row = SDRow num (num option) ((num # num) list)
End
Datatype:
  sd_query = SDReading num | SDMember num | SDSlot num | SDOrigin num | SDStep num num
End
Datatype:
  sd_answer = SDNat num | SDBool bool | SDLocal bool num
End

Definition sd_labels_def:
  sd_labels (rows:(num # sd_row) list) = MAP FST rows
End
Definition sd_at_def:
  sd_at rows a = case ALOOKUP rows a of NONE => SDRow 0 NONE [] | SOME r => r
End
Definition sd_value_def: sd_value (SDRow v handleOpt hops) = v
End
Definition sd_origin_def: sd_origin (SDRow v handleOpt hops) = handleOpt
End
Definition sd_paths_def: sd_paths (SDRow v handleOpt hops) = hops
End
Definition sd_local_def:
  sd_local NONE = SDLocal F 0 /\ sd_local (SOME n) = SDLocal T n
End
Definition sd_read_def:
  sd_read rows (SDReading a) = SDNat (sd_value (sd_at rows a)) /\
  sd_read rows (SDMember a) = SDBool (MEM a (sd_labels rows)) /\
  sd_read rows (SDSlot i) = sd_local (oEL i (sd_labels rows)) /\
  sd_read rows (SDOrigin a) = sd_local (sd_origin (sd_at rows a)) /\
  sd_read rows (SDStep a j) = sd_local (ALOOKUP (sd_paths (sd_at rows a)) j)
End

Theorem sd_local_injective[simp]:
  sd_local x = sd_local y <=> x = y
Proof Cases_on `x` >> Cases_on `y` >> simp[sd_local_def]
QED

Theorem sd_missing:
  ~MEM a (sd_labels rows) ==> sd_at rows a = SDRow 0 NONE []
Proof
  strip_tac >> `ALOOKUP rows a = NONE` by metis_tac[ALOOKUP_NONE,sd_labels_def] >>
  simp[sd_at_def]
QED

Theorem sd_absent:
  ~MEM a (sd_labels rows) ==>
  sd_read rows (SDReading a) = SDNat 0 /\
  sd_read rows (SDMember a) = SDBool F /\
  sd_read rows (SDOrigin a) = SDLocal F 0 /\
  sd_read rows (SDStep a j) = SDLocal F 0
Proof simp[sd_read_def,sd_missing,sd_value_def,sd_origin_def,sd_paths_def,sd_local_def]
QED

(* Route lists are compared as local partial maps. Their serialization
   order (and the existence of unreachable duplicate entries) is immaterial. *)
Definition sd_row_equal_def:
  sd_row_equal x y <=>
    sd_value x = sd_value y /\ sd_origin x = sd_origin y /\
    !i. ALOOKUP (sd_paths x) i = ALOOKUP (sd_paths y) i
End
Definition sd_equal_def:
  sd_equal left right <=>
    sd_labels left = sd_labels right /\
    !a. MEM a (sd_labels left) ==> sd_row_equal (sd_at left a) (sd_at right a)
End

Theorem sd_slot_ext:
  !xs ys:'a list. (!i. oEL i xs = oEL i ys) ==> xs = ys
Proof
  Induct
  >- (Cases >> simp[] >> qexists_tac `0` >> simp[oEL_def]) >>
  gen_tac >> Cases
  >- (simp[] >> qexists_tac `0` >> simp[oEL_def]) >>
  strip_tac >> simp[] >> conj_tac
  >- (qpat_x_assum `!i. oEL _ _ = _` (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
  first_x_assum irule >> gen_tac >>
  qpat_x_assum `!i. oEL _ _ = _` (qspec_then `SUC i` mp_tac) >> simp[oEL_def]
QED

Theorem sd_public_equal:
  (!q. sd_read left q = sd_read right q) <=> sd_equal left right
Proof
  eq_tac
  >- (strip_tac >> simp[sd_equal_def] >> conj_tac
      >- (irule sd_slot_ext >> gen_tac >>
          qpat_x_assum `!q. _` (qspec_then `SDSlot i` mp_tac) >> simp[sd_read_def]) >>
      gen_tac >> strip_tac >> simp[sd_row_equal_def] >>
      rpt conj_tac
      >- (qpat_x_assum `!q. _` (qspec_then `SDReading a` mp_tac) >> simp[sd_read_def])
      >- (qpat_x_assum `!q. _` (qspec_then `SDOrigin a` mp_tac) >> simp[sd_read_def])
      >> gen_tac >> qpat_x_assum `!q. _` (qspec_then `SDStep a i` mp_tac) >> simp[sd_read_def]) >>
  simp[sd_equal_def] >> strip_tac >> Cases >>
  simp[sd_read_def,sd_local_injective] >>
  metis_tac[sd_row_equal_def,sd_missing]
QED
