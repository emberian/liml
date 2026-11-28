Theory dependentCoordinateDescent
Ancestors
  dependentCoordinateInterpolation dependentCoordinateProgram dependentCoordinateFiber
  alist list option pair arithmetic

(* Encode each advertised channel and its result in its own row. A value
   zero and an absent value occupy different rows. The order is the
   receiver's declared sequence of observations. *)
Definition dcc_row_def:
  dcc_row (k:num) NONE = [k] /\ dcc_row k (SOME v) = [k;v]
End

Definition dcc_view_def:
  dcc_view channels names rows =
    MAP (λk. dcc_row k (OPTION_BIND (ALOOKUP channels k) (λp. dcp_eval p rows))) names
End

Theorem dcc_row_injective[simp]:
  (dcc_row i x = dcc_row j y) <=> i = j /\ x = y
Proof Cases_on `x` >> Cases_on `y` >> simp[dcc_row_def]
QED

Theorem dcc_view_exact:
  dcc_view channels names xs = dcc_view channels names ys <=>
  !k. MEM k names ==>
    OPTION_BIND (ALOOKUP channels k) (λp. dcp_eval p xs) =
    OPTION_BIND (ALOOKUP channels k) (λp. dcp_eval p ys)
Proof simp[dcc_view_def,MAP_EQ_f]
QED

(* This is the inverse image computed by the coordinate return checker for
   real reported channel/value pairs, including the partial/absent case. *)
Triviality dcc_number:
  (dcc_row k v = [k;x]) <=> v = SOME x
Proof Cases_on `v` >> simp[dcc_row_def]
QED

Triviality dcc_read:
  dc_read ctx x cs k = OPTION_BIND (ALOOKUP cs k) (λp. dcp_eval p (ctx x))
Proof simp[dc_read_def] >> Cases_on `ALOOKUP cs k` >> simp[]
QED

Theorem dcc_inverse_image:
  MEM x (dc_candidates ctx domain channels observed) <=>
  MEM x domain /\
  dcc_view channels (MAP FST observed) (ctx x) = MAP (λ(k,v). [k;v]) observed
Proof
  simp[dc_candidate_exact,dcc_view_def,MAP_MAP_o,combinTheory.o_DEF,MAP_EQ_f,
       FORALL_PROD,dcc_read,dcc_number]
QED

(* A compatible finite observer has actual source code at its destination.
   The first matching table entry is safe precisely when every source
   presenting that same document asks for the same observable outcome. *)
Definition dcc_descends_def:
  dcc_descends rows view obs <=>
    !x y. MEM x rows /\ MEM y rows /\ view x = view y ==> obs x = obs y
End

Definition dcc_compile_def:
  dcc_compile rows view obs = dci_compile (MAP (λx. (view x,obs x)) rows)
End

Triviality dcc_lookup:
  dcc_descends rows view obs /\ MEM x rows ==>
    ALOOKUP (MAP (λy. (view y,obs y)) rows) (view x) = SOME (obs x)
Proof
  strip_tac >>
  Cases_on `ALOOKUP (MAP (λy. (view y,obs y)) rows) (view x)`
  >- (fs[ALOOKUP_NONE,MAP_MAP_o,combinTheory.o_DEF,MEM_MAP] >> metis_tac[]) >>
  imp_res_tac ALOOKUP_MEM >> fs[MEM_MAP,dcc_descends_def] >> metis_tac[]
QED

Theorem dcc_internal_descent:
  dcc_descends rows view obs <=>
  !x. MEM x rows ==> dcp_eval (dcc_compile rows view obs) (view x) = obs x
Proof
  eq_tac >- (rw[dcc_compile_def,dci_compile_exact] >> simp[dcc_lookup]) >>
  simp[dcc_descends_def] >> metis_tac[]
QED

Theorem dcc_exists_iff:
  (?program. !x. MEM x rows ==> dcp_eval program (view x) = obs x) <=>
  dcc_descends rows view obs
Proof eq_tac >- (simp[dcc_descends_def] >> metis_tac[]) >> metis_tac[dcc_internal_descent]
QED

Theorem dcc_compose:
  dcc_descends rows first obs /\
  dcc_descends (MAP first rows) second (dcp_eval (dcc_compile rows first obs)) ==>
  dcc_descends rows (second o first) obs
Proof
  simp[dcc_descends_def,MEM_MAP,combinTheory.o_DEF] >>
  metis_tac[dcc_internal_descent,dcc_descends_def]
QED

(* A decoder for the composite already descends to the first image.
   Compiling there yields a partial observer on intermediate documents.
   Exactly its attained values, including NONE, must descend again. *)
Theorem dcc_factor_stages:
  dcc_descends rows (second o first) obs <=>
  dcc_descends rows first obs /\
  dcc_descends (MAP first rows) second (dcp_eval (dcc_compile rows first obs))
Proof
  reverse eq_tac >- metis_tac[dcc_compose] >>
  strip_tac >>
  `dcc_descends rows first obs` by
    (fs[dcc_descends_def,combinTheory.o_DEF] >> metis_tac[]) >>
  simp[] >> drule (iffLR dcc_internal_descent) >> strip_tac >>
  simp[dcc_descends_def,MEM_MAP] >> rpt strip_tac >> gvs[] >>
  fs[dcc_descends_def,combinTheory.o_DEF] >> metis_tac[]
QED

Theorem dcc_staged_code:
  dcc_descends rows (second o first) obs /\ MEM x rows ==>
  dcp_eval (dcc_compile (MAP first rows) second (dcp_eval (dcc_compile rows first obs)))
    (second (first x)) = dcp_eval (dcc_compile rows (second o first) obs) (second (first x))
Proof
  strip_tac >> drule (iffLR dcc_factor_stages) >> strip_tac >>
  `MEM (first x) (MAP first rows)` by (simp[MEM_MAP] >> metis_tac[]) >>
  imp_res_tac (iffLR dcc_internal_descent) >> gvs[combinTheory.o_DEF]
QED
