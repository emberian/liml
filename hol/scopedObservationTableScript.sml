Theory scopedObservationTable
Ancestors list option pair

(* An observer sees the ordinal of the original occurrence. Repeated
   alternatives can therefore produce different observations. *)
Definition soi_table_def:
  soi_table (read:num -> 'a -> 'b option) alternatives =
    OPT_MMAP (λi. let a = EL i alternatives in OPTION_MAP ($, a) (read i a))
             (GENLIST I (LENGTH alternatives))
End

Triviality soi_mmap_rel:
  !xs ys. OPT_MMAP f xs = SOME ys <=>
          LIST_REL (λx y. f x = SOME y) xs ys
Proof
  Induct >> Cases_on `ys` >> simp[OPTION_BIND_SOME,OPTION_MAP_EQ_SOME]
QED

Triviality soi_pair_cell:
  OPTION_MAP ($, a) m = SOME p <=>
  FST p = a /\ m = SOME (SND p)
Proof Cases_on `p` >> simp[] >> metis_tac[]
QED

Theorem soi_table_at:
  soi_table read alternatives = SOME rows <=>
  LENGTH rows = LENGTH alternatives /\
  !i. i < LENGTH alternatives ==>
      FST (EL i rows) = EL i alternatives /\
      read i (EL i alternatives) = SOME (SND (EL i rows))
Proof
  simp[soi_table_def,soi_mmap_rel,LIST_REL_EL_EQN,EL_GENLIST,soi_pair_cell] >>
  metis_tac[]
QED

Theorem soi_table_fault:
  soi_table read alternatives = NONE <=>
  ?i. i < LENGTH alternatives /\ read i (EL i alternatives) = NONE
Proof
  once_rewrite_tac[GSYM NOT_IS_SOME_EQ_NONE] >>
  pure_rewrite_tac[soi_table_def,IS_SOME_OPT_MMAP,EVERY_MAP] >>
  simp[EXISTS_MEM,MEM_GENLIST,IS_SOME_MAP] >> metis_tac[]
QED

Theorem soi_table_cong:
  (!i. i < LENGTH alternatives ==>
       read i (EL i alternatives) = read' i (EL i alternatives)) ==>
  soi_table read alternatives = soi_table read' alternatives
Proof
  rw[soi_table_def] >> irule OPT_MMAP_cong >> simp[MEM_GENLIST]
QED

Theorem soi_table_mem:
  soi_table read alternatives = SOME rows ==>
  (MEM v (MAP SND rows) <=>
   ?i. i < LENGTH alternatives /\ read i (EL i alternatives) = SOME v)
Proof
  rw[soi_table_at,MEM_EL] >> metis_tac[EL_MAP,SOME_11]
QED
