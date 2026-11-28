Theory presentedClockMergeSupport
Ancestors presentedClockMerge presentedClockPartition list pair arithmetic option

(* Keep each payment with the point and citation that paid it, including
   repeat payments. Class selection preserves the archive's order. *)
Definition pcmv_local_def:
  pcmv_local labels c (rows:(num # num # num) list) =
    FILTER (λr. pcp_label labels (pcm_point r) = c) rows
End

Definition pcmv_tag_def:
  pcmv_tag (rows:(num # num # num) list) =
    (if EXISTS (λr. pcm_value r = 0) rows then 1n else 0) +
    (if EXISTS (λr. pcm_value r = 1) rows then 2 else 0)
End

Theorem pcmv_local_mem:
  MEM r (pcmv_local labels c rows) <=>
  MEM r rows /\ pcp_label labels (pcm_point r) = c
Proof simp[pcmv_local_def,MEM_FILTER] >> metis_tac[]
QED

Theorem pcmv_local_append:
  pcmv_local labels c (xs ++ ys) =
  pcmv_local labels c xs ++ pcmv_local labels c ys
Proof simp[pcmv_local_def,FILTER_APPEND_DISTRIB]
QED

(* Equality of these lists preserves the exact multiplicity of each paid
   row, even if the same origin is cited more than once. *)
Theorem pcmv_occurrences:
  !rows. FILTER (λa. a = r) (pcmv_local labels c rows) =
    if pcp_label labels (pcm_point r) = c then FILTER (λa. a = r) rows else []
Proof Induct >> rw[pcmv_local_def,FILTER] >> gvs[pcmv_local_def] >>
  Cases_on `h = r` >> gvs[]
QED

Theorem pcmv_origins:
  MAP pcm_origin (pcmv_local labels c rows) = pcm_origins (pcp_label labels) rows c
Proof simp[pcmv_local_def,pcm_origins_def]
QED

Definition pcmv_has_def:
  pcmv_has rows v <=> ?r. MEM r rows /\ pcm_value r = v
End

Theorem pcmv_tag_cases:
  (pcmv_tag rows = 0 <=> ~pcmv_has rows 0 /\ ~pcmv_has rows 1) /\
  (pcmv_tag rows = 1 <=>  pcmv_has rows 0 /\ ~pcmv_has rows 1) /\
  (pcmv_tag rows = 2 <=> ~pcmv_has rows 0 /\  pcmv_has rows 1) /\
  (pcmv_tag rows = 3 <=>  pcmv_has rows 0 /\  pcmv_has rows 1)
Proof rw[pcmv_tag_def,EXISTS_MEM,pcmv_has_def] >> metis_tac[]
QED

Theorem pcmv_has_local:
  pcmv_has (pcmv_local labels c rows) v <=>
  ?r. MEM r rows /\ pcp_label labels (pcm_point r) = c /\ pcm_value r = v
Proof simp[pcmv_has_def,pcmv_local_mem,CONJ_ASSOC]
QED

Definition pcmv_bits_def:
  pcmv_bits rows <=> !r. MEM r rows ==> pcm_value r = 0n \/ pcm_value r = 1
End

Theorem pcmv_unknown:
  pcmv_bits rows ==>
  (pcmv_tag (pcmv_local labels c rows) = 0 <=> ~MEM c (pcm_forced (pcp_label labels) rows))
Proof simp[pcmv_bits_def,pcmv_tag_cases,pcmv_has_local,pcm_forced_mem] >> metis_tac[]
QED

Theorem pcmv_consistency:
  pcmv_bits rows ==>
  (pcm_consistent (pcp_label labels) rows <=> !c. pcmv_tag (pcmv_local labels c rows) <> 3)
Proof simp[pcmv_bits_def,pcm_consistent_exact,pcmv_tag_cases,pcmv_has_local] >>
  rpt strip_tac >> eq_tac >> rpt strip_tac >> metis_tac[DECIDE ``0n <> 1``]
QED

Theorem pcmv_seed:
  pcmv_bits rows /\ pcm_consistent (pcp_label labels) rows ==>
  (pcm_seed (pcp_label labels) rows c = NONE <=> pcmv_tag (pcmv_local labels c rows) = 0) /\
  (pcm_seed (pcp_label labels) rows c = SOME 0 <=> pcmv_tag (pcmv_local labels c rows) = 1) /\
  (pcm_seed (pcp_label labels) rows c = SOME 1 <=> pcmv_tag (pcmv_local labels c rows) = 2)
Proof
  strip_tac >>
  `pcmv_tag (pcmv_local labels c rows) <> 3` by metis_tac[pcmv_consistency] >>
  gvs[pcm_seed_none,pcmv_unknown,pcm_seed_exact,pcmv_tag_cases,pcmv_has_local] >>
  metis_tac[]
QED

(* An unknown class allows every partial assignment. Conflict admits none;
   each one-sided measurement forces its bit. This specification also
   applies to partial assignments defined beyond the current roster. *)
Definition pcmv_permits_def:
  pcmv_permits tag assigned <=> tag = 0n \/
    (tag = 1 /\ assigned = SOME 0n) \/ (tag = 2 /\ assigned = SOME 1)
End

Theorem pcmv_local_realization:
  pcmv_bits rows ==>
  (pcmv_permits (pcmv_tag rows) a <=> !r. MEM r rows ==> a = SOME (pcm_value r))
Proof
  simp[pcmv_bits_def,pcmv_permits_def,pcmv_tag_cases,pcmv_has_def] >>
  metis_tac[SOME_11,DECIDE ``0n <> 1``]
QED

Theorem pcmv_assignment_exact:
  pcmv_bits rows ==>
  ((!r. MEM r rows ==> a (pcp_label labels (pcm_point r)) = SOME (pcm_value r)) <=>
   !c. pcmv_permits (pcmv_tag (pcmv_local labels c rows)) (a c))
Proof
  strip_tac >> `!c. pcmv_bits (pcmv_local labels c rows)` by
    (fs[pcmv_bits_def,pcmv_local_mem] >> metis_tac[]) >>
  simp[pcmv_local_realization,pcmv_local_mem] >> metis_tac[]
QED

(* Merging branch archives joins the supported bits and preserves the
   intersection of the two sets of compatible partial readings. *)
Definition pcmv_join_def:
  pcmv_join (a:num) b = if a = 0 then b else if b = 0 \/ a = b then a else 3n
End

Theorem pcmv_tag_append:
  pcmv_tag (xs ++ ys) = pcmv_join (pcmv_tag xs) (pcmv_tag ys)
Proof
  Cases_on `EXISTS (λr:num#num#num. pcm_value r = 0n) xs` >>
  Cases_on `EXISTS (λr:num#num#num. pcm_value r = 1n) xs` >>
  Cases_on `EXISTS (λr:num#num#num. pcm_value r = 0n) ys` >>
  Cases_on `EXISTS (λr:num#num#num. pcm_value r = 1n) ys` >>
  simp[pcmv_tag_def,pcmv_join_def,EXISTS_APPEND]
QED

Theorem pcmv_permits_append:
  pcmv_permits (pcmv_tag (xs ++ ys)) a <=>
  pcmv_permits (pcmv_tag xs) a /\ pcmv_permits (pcmv_tag ys) a
Proof
  Cases_on `a = SOME 0` >> Cases_on `a = SOME 1` >>
  rw[pcmv_tag_append,pcmv_join_def,pcmv_permits_def] >> gvs[] >> metis_tac[]
QED
