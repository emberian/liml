Theory observationPositions
Ancestors list rich_list option pair sorting

(* Enumerating destination rows preserves every occurrence of a reading. *)
Definition sopos_indices_def:
  sopos_indices (rows : ('a # 'b) list) v =
    FILTER (λi. SND (EL i rows) = v) (GENLIST I (LENGTH rows))
End

Theorem sopos_indices_mem:
  MEM i (sopos_indices rows v) <=> i < LENGTH rows /\ SND (EL i rows) = v
Proof simp[sopos_indices_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED

Theorem sopos_indices_distinct:
  ALL_DISTINCT (sopos_indices rows v)
Proof simp[sopos_indices_def,FILTER_ALL_DISTINCT,ALL_DISTINCT_GENLIST]
QED

Theorem sopos_indices_sorted:
  SORTED $< (sopos_indices rows v)
Proof
  rw[sopos_indices_def] >> irule SORTED_FILTER >>
  simp[GSYM COUNT_LIST_GENLIST,sorted_lt_count_list,arithmeticTheory.transitive_LESS]
QED

Theorem sopos_indices_cons:
  sopos_indices (h::rows) v =
    let later = MAP SUC (sopos_indices rows v) in
    if SND h = v then 0::later else later
Proof
  rw[sopos_indices_def,GSYM COUNT_LIST_GENLIST,COUNT_LIST_def,FILTER_MAP,combinTheory.o_DEF]
QED

Theorem sopos_indices_length:
  LENGTH (sopos_indices rows v) = LENGTH (FILTER (λr. SND r = v) rows)
Proof
  Induct_on `rows` >- simp[sopos_indices_def] >> rw[sopos_indices_cons]
QED

Triviality sopos_shift_at:
  (oEL k (MAP SUC xs) = SOME (SUC i) <=> oEL k xs = SOME i) /\
  oEL k (MAP SUC xs) <> SOME 0
Proof Cases_on `k < LENGTH xs` >> simp[oEL_EQ_EL,EL_MAP]
QED

Theorem sopos_indices_ordinal:
  !rows k i. oEL k (sopos_indices rows v) = SOME i <=>
    i < LENGTH rows /\ SND (EL i rows) = v /\
    k = LENGTH (FILTER (λr. SND r = v) (TAKE i rows))
Proof
  Induct >- simp[sopos_indices_def,oEL_def] >>
  rpt gen_tac >> Cases_on `i` >> Cases_on `k` >> Cases_on `SND h = v` >>
  simp[sopos_indices_cons,sopos_shift_at,oEL_def]
QED
