Theory openImageAssembler
Ancestors
  openImage alist list option pair arithmetic

(* Root is always pc 0. Other vertices are precisely the distinct nonempty
   histories with a row. An unlisted successor enters the final Stop.
   Rows label histories by the next question, using ordinary ALOOKUP. *)
Definition oia_vertices_def:
  oia_vertices (rows:(num list # num) list) =
    [] :: nub (FILTER (λw. w <> []) (MAP FST rows))
End

Definition oia_index_def:
  oia_index [] w = 0 /\
  oia_index (h::t) w = if h = w then 0 else SUC (oia_index t w)
End

Definition oia_addr_def:
  oia_addr rows w = oia_index (oia_vertices rows) w
End

Definition oia_fallback_def:
  oia_fallback rows = LENGTH (oia_vertices rows)
End

(* There is one branch per distinct answer whose successor has a row. *)
Definition oia_answers_def:
  oia_answers rows w =
    nub (MAP LAST (FILTER (λv. v <> [] /\ FRONT v = w) (MAP FST rows)))
End

Definition oia_cases_def:
  oia_cases rows w = MAP (λr. (r,oia_addr rows (w ++ [r]))) (oia_answers rows w)
End

Definition oia_node_def:
  oia_node rows w = case ALOOKUP rows w of
    NONE => OIStop 0 0 0
  | SOME key => OIAsk key (oia_cases rows w) (oia_fallback rows)
End

Definition oia_compile_def:
  oia_compile rows = MAP (oia_node rows) (oia_vertices rows) ++ [OIStop 0 0 0]
End

Theorem oia_member:
  MEM w (oia_vertices rows) <=> w = [] \/ MEM w (MAP FST rows)
Proof
  simp[oia_vertices_def,MEM_nub,MEM_FILTER] >> metis_tac[]
QED

Theorem oia_entry:
  oia_addr rows [] = 0
Proof
  simp[oia_addr_def,oia_vertices_def,oia_index_def]
QED

Theorem oia_index_bound:
  !vs w. oia_index vs w <= LENGTH vs
Proof
  Induct >> simp[oia_index_def] >> rw[] >> simp[]
QED

Theorem oia_index_absent:
  !vs w. ~MEM w vs ==> oia_index vs w = LENGTH vs
Proof
  Induct >> simp[oia_index_def] >> rw[] >> simp[]
QED

Theorem oia_fetch_index:
  !vs. oi_fetch (MAP f vs ++ [last]) (oia_index vs w) =
       SOME (if MEM w vs then f w else last)
Proof
  Induct >> simp[oia_index_def,oi_fetch_def] >> rw[] >> simp[oi_fetch_def] >> metis_tac[]
QED

Theorem oia_fetch_node:
  MEM w (oia_vertices rows) ==>
   oi_fetch (oia_compile rows) (oia_addr rows w) = SOME (oia_node rows w)
Proof
  simp[oia_compile_def,oia_addr_def,oia_fetch_index]
QED

Theorem oia_fetch:
  ALOOKUP rows w = SOME key ==>
   oi_fetch (oia_compile rows) (oia_addr rows w) =
     SOME (OIAsk key (oia_cases rows w) (oia_fallback rows))
Proof
  strip_tac >> `MEM w (oia_vertices rows)` by metis_tac[oia_member,ALOOKUP_NONE,NOT_SOME_NONE] >>
  simp[oia_fetch_node,oia_node_def]
QED

Theorem oia_answers_exact:
  MEM r (oia_answers rows w) <=> MEM (w ++ [r]) (MAP FST rows)
Proof
  simp[oia_answers_def,MEM_nub,MEM_MAP,MEM_FILTER,GSYM SNOC_APPEND] >>
  eq_tac >> strip_tac
  >- (Cases_on `y` using SNOC_CASES >> gvs[] >> metis_tac[]) >>
  qexists_tac `SNOC r w` >> simp[] >> metis_tac[]
QED

Theorem oia_next:
  oi_next (oia_cases rows w) (oia_fallback rows) r = oia_addr rows (w ++ [r])
Proof
  Cases_on `MEM r (oia_answers rows w)`
  >- simp[oi_next_def,oia_cases_def,ALOOKUP_TABULATE] >>
  `~MEM (w ++ [r]) (oia_vertices rows)` by
      (simp[oia_member] >> metis_tac[oia_answers_exact]) >>
  `ALOOKUP (oia_cases rows w) r = NONE` by
      (simp[ALOOKUP_NONE,oia_cases_def,MAP_MAP_o,combinTheory.o_DEF]) >>
  simp[oi_next_def,oia_fallback_def,oia_addr_def,oia_index_absent]
QED

Theorem oia_advance:
  ALOOKUP rows w = SOME key ==>
   oi_advance (oia_compile rows) (oia_addr rows w) key r =
      SOME (oia_addr rows (w ++ [r]))
Proof
  strip_tac >> drule oia_fetch >> strip_tac >> simp[oi_advance_def,oia_next]
QED

Theorem oia_length:
  LENGTH (oia_compile rows) = SUC (oia_fallback rows)
Proof
  simp[oia_compile_def,oia_fallback_def,ADD1]
QED

Theorem oia_node_ok:
  oi_node_ok (LENGTH (oia_compile rows)) (oia_node rows w)
Proof
  Cases_on `ALOOKUP rows w` >>
  simp[oia_node_def,oi_node_ok_def,oia_length,oia_cases_def,MAP_MAP_o,combinTheory.o_DEF,
       EVERY_MAP,EVERY_MEM,oia_answers_def,oia_addr_def,oia_fallback_def] >>
  metis_tac[oia_index_bound,LESS_EQ_IMP_LESS_SUC]
QED

Theorem oia_valid:
  oi_image_ok (oia_compile rows) 0
Proof
  rw[oi_image_ok_def,oia_length] >>
  simp[oia_compile_def,EVERY_MEM,MEM_MAP] >> rpt strip_tac >> gvs[oi_node_ok_def] >>
  metis_tac[oia_node_ok,oia_length]
QED

(* Labels with conflicting entries follow association-list precedence; each
   distinct registered history still has its own program counter. *)
Theorem oia_addr_faithful:
  MEM v (oia_vertices rows) /\ MEM w (oia_vertices rows) ==>
   (oia_addr rows v = oia_addr rows w <=> v = w)
Proof
  strip_tac >> eq_tac >> simp[oia_addr_def] >> strip_tac >>
  `oi_fetch (MAP I (oia_vertices rows) ++ [[]]) (oia_index (oia_vertices rows) v) = SOME v`
     by simp[oia_fetch_index] >>
  `oi_fetch (MAP I (oia_vertices rows) ++ [[]]) (oia_index (oia_vertices rows) w) = SOME w`
     by simp[oia_fetch_index] >>
  metis_tac[SOME_11]
QED
