Theory conversionFunctionLinkSyntax
Ancestors
  conversionSource openImage list option arithmetic

Datatype:
  cf_ref = CFRel cs_phase | CFCap num
End

Datatype:
  cf_tree = CFStop | CFNext cf_ref 'a cf_tree
          | CFCase cf_ref num num cf_tree cf_tree
End

Definition cf_join_def:
  cf_join CFStop k = k /\
  cf_join (CFNext r a t) k = CFNext r a (cf_join t k) /\
  cf_join (CFCase r i v t f) k = CFCase r i v (cf_join t k) (cf_join f k)
End

Definition cfl_map_ref_def:
  cfl_map_ref f (CFRel ph) = CFRel ph /\
  cfl_map_ref f (CFCap k) = CFCap (f k)
End

Definition cfl_map_def:
  cfl_map f CFStop = CFStop /\
  cfl_map f (CFNext r a t) = CFNext (cfl_map_ref f r) a (cfl_map f t) /\
  cfl_map f (CFCase r i v t e) =
    CFCase (cfl_map_ref f r) i v (cfl_map f t) (cfl_map f e)
End

Definition cfl_index_def[simp]:
  cfl_index CSNow = 0 /\ cfl_index (CSPast k) = SUC k
End

Definition cfl_phase_def[simp]:
  cfl_phase 0 = CSNow /\ cfl_phase (SUC k) = CSPast k
End

(* Relative references beyond the live prefix skip the entire pool. *)
Definition cfl_address_def:
  cfl_address n m (CFRel ph) =
    (if cfl_index ph < n then ph else cfl_phase (cfl_index ph + m)) /\
  cfl_address n m (CFCap k) = cfl_phase (n + k)
End

Definition cfl_decode_def:
  cfl_decode n m ph =
    let d = cfl_index ph in
      if d < n then CFRel ph
      else if d < n + m then CFCap (d - n)
      else CFRel (cfl_phase (d - m))
End

Definition cfl_valid_def[simp]:
  (cfl_valid m (CFRel ph) <=> T) /\ (cfl_valid m (CFCap k) <=> k < m)
End

Definition cfl_lookup_def:
  cfl_lookup live pool (CFRel ph) = cs_at ph live /\
  cfl_lookup live pool (CFCap k) = oi_fetch pool k
End

Theorem cfl_phase_index[simp]:
  cfl_phase (cfl_index ph) = ph
Proof Cases_on `ph` >> simp[]
QED

Theorem cfl_index_phase[simp]:
  cfl_index (cfl_phase i) = i
Proof Cases_on `i` >> simp[]
QED

Theorem cfl_at_index:
  cs_at ph xs = oi_fetch xs (cfl_index ph)
Proof Cases_on `ph` >> simp[cs_at_def]
QED

Theorem cfl_decode_address:
  !r. cfl_valid m r ==> cfl_decode n m (cfl_address n m r) = r
Proof
  Cases >> simp[cfl_address_def,cfl_decode_def] >> rw[] >> fs[] >> decide_tac
QED

Theorem cfl_fetch_append:
  !xs i ys. oi_fetch (xs ++ ys) i =
    if i < LENGTH xs then oi_fetch xs i else oi_fetch ys (i - LENGTH xs)
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[oi_fetch_def]
QED

Theorem cfl_fetch_outside:
  LENGTH xs <= i ==> oi_fetch xs i = NONE
Proof
  metis_tac[oi_fetch_defined,IS_SOME_EXISTS,option_CLAUSES,NOT_LESS_EQUAL,option_nchotomy]
QED

Theorem cfl_address_lookup:
  !r. cs_at (cfl_address (LENGTH live) (LENGTH pool) r) (live ++ pool) =
      cfl_lookup live pool r
Proof
  Cases >> simp[cfl_lookup_def,cfl_address_def,cfl_at_index,cfl_fetch_append] >>
  rw[] >> fs[] >> imp_res_tac cfl_fetch_outside >>
  simp[cfl_fetch_outside] >> decide_tac
QED
