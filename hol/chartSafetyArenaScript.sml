Theory chartSafetyArena
Ancestors list rich_list pair arithmetic sorting

Datatype:
  cg_action = CGMove bool (num list)
End
Datatype:
  cg_node = CGNode num bool (cg_action list)
End
Datatype:
  cg_chart = CGEdge num num (num list)
End

Definition cg_kind_def:
  cg_kind (CGNode k safe moves) = k
End
Definition cg_safe_def:
  cg_safe (CGNode k safe moves) = safe
End
Definition cg_moves_def:
  cg_moves (CGNode k safe moves) = moves
End
Definition cg_consent_def:
  cg_consent (CGMove consent targets) = consent
End
Definition cg_targets_def:
  cg_targets (CGMove consent targets) = targets
End
Definition cg_src_def:
  cg_src (CGEdge s t p) = s
End
Definition cg_dst_def:
  cg_dst (CGEdge s t p) = t
End

(* Total table access keeps the extracted checker defined on malformed packets. *)
Definition cg_nth_def:
  cg_nth d [] i = d /\
  cg_nth d (h::t) i = (if i = 0 then h else cg_nth d t (i-1))
End
Theorem cg_nth_el:
  !xs i. i < LENGTH xs ==> cg_nth d xs i = EL i xs
Proof
  Induct >> simp[] >> gen_tac >> Cases >> simp[cg_nth_def]
QED

Definition cg_width_def:
  cg_width states = SUC (MAX_LIST (MAP (λq. LENGTH (cg_moves q)) states))
End
Definition cg_states_def:
  cg_states charts = MAP (λr. (cg_src r,cg_dst r)) (FLAT charts)
End
Definition cg_row_edges_def:
  cg_row_edges w (CGEdge s t p) =
    GENLIST (λa. (s*w+a,t*w+cg_nth 0 p a)) (LENGTH p)
End
Definition cg_edges_def:
  cg_edges states charts = FLAT (MAP (cg_row_edges (cg_width states)) (FLAT charts))
End

Definition cg_node_ok_def:
  cg_node_ok n q <=>
    cg_kind q < 4 /\ (2 <= cg_kind q \/ NULL (cg_moves q)) /\
    EVERY (λa. ALL_DISTINCT (cg_targets a) /\ EVERY (λt. t < n) (cg_targets a))
          (cg_moves q)
End
Definition cg_perm_ok_def:
  cg_perm_ok m n (p : num list) <=>
    LENGTH p = m /\ ALL_DISTINCT p /\ EVERY (λb. b < n) p /\
    EVERY (λb. MEM b p) (COUNT_LIST n)
End
(* Forward and backward images use the rows of this particular generator. *)
Definition cg_transfer_def:
  cg_transfer gen left right <=>
    cg_consent left = cg_consent right /\
    EVERY (λu. EXISTS (λr. cg_src r = u /\ MEM (cg_dst r) (cg_targets right)) gen)
          (cg_targets left) /\
    EVERY (λv. EXISTS (λr. cg_dst r = v /\ MEM (cg_src r) (cg_targets left)) gen)
          (cg_targets right)
End
Definition cg_row_ok_def:
  cg_row_ok states gen (CGEdge s t p) <=>
    s < LENGTH states /\ t < LENGTH states /\
    let l = cg_nth (CGNode 0 F []) states s ;
        r = cg_nth (CGNode 0 F []) states t
    in cg_kind l = cg_kind r /\ cg_safe l = cg_safe r /\
       cg_perm_ok (LENGTH (cg_moves l)) (LENGTH (cg_moves r)) p /\
       EVERY (λa. cg_transfer gen (cg_nth (CGMove F []) (cg_moves l) a)
             (cg_nth (CGMove F []) (cg_moves r) (cg_nth 0 p a))) (COUNT_LIST (LENGTH p))
End
Definition cg_generator_ok_def:
  cg_generator_ok states gen <=>
    ALL_DISTINCT (MAP cg_src gen) /\ ALL_DISTINCT (MAP cg_dst gen) /\
    EVERY (cg_row_ok states gen) gen
End
Definition cg_wellformed_def:
  cg_wellformed states charts <=>
    EVERY (cg_node_ok (LENGTH states)) states /\ EVERY (cg_generator_ok states) charts
End

Theorem cg_row_kind:
  cg_src r = s /\ cg_dst r = t <=> ?p. r = CGEdge s t p
Proof Cases_on `r` >> simp[cg_src_def,cg_dst_def] >> metis_tac[]
QED

Theorem cg_states_exact:
  MEM (s,t) (cg_states charts) <=>
  ?gen p. MEM gen charts /\ MEM (CGEdge s t p) gen
Proof
  simp[cg_states_def,MEM_MAP,MEM_FLAT,PULL_EXISTS] >>
  metis_tac[cg_row_kind,cg_src_def,cg_dst_def]
QED

Theorem cg_row_edges_exact:
  MEM (x,y) (cg_row_edges w r) <=>
  ?s t p a. r = CGEdge s t p /\ a < LENGTH p /\ x = s*w+a /\ y = t*w+EL a p
Proof
  Cases_on `r` >> simp[cg_row_edges_def,MEM_GENLIST] >> metis_tac[cg_nth_el]
QED

Theorem cg_edges_exact:
  MEM (x,y) (cg_edges states charts) <=>
  ?gen s t p a. MEM gen charts /\ MEM (CGEdge s t p) gen /\ a < LENGTH p /\
    x = s * cg_width states + a /\ y = t * cg_width states + EL a p
Proof
  simp[cg_edges_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,cg_row_edges_exact] >> metis_tac[]
QED

Theorem cg_width_bound:
  s < LENGTH states ==> LENGTH (cg_moves (EL s states)) < cg_width states
Proof
  strip_tac >>
  `MEM (LENGTH (cg_moves (EL s states))) (MAP (λq. LENGTH (cg_moves q)) states)`
    by (simp[MEM_MAP] >> metis_tac[MEM_EL]) >>
  drule MAX_LIST_PROPERTY >> simp[cg_width_def]
QED

Theorem cg_perm_exact:
  cg_perm_ok m n p <=>
    LENGTH p = m /\
    (!a. a < LENGTH p ==> EL a p < n) /\
    (!b. b < n ==> ?a. a < LENGTH p /\ EL a p = b) /\
    (!a b. a < LENGTH p /\ b < LENGTH p ==> (EL a p = EL b p <=> a = b))
Proof
  simp[cg_perm_ok_def,EVERY_MEM,MEM_COUNT_LIST,EL_ALL_DISTINCT_EL_EQ] >>
  metis_tac[MEM_EL]
QED

Theorem cg_perm_list:
  cg_perm_ok m n p <=> LENGTH p = m /\ PERM p (COUNT_LIST n)
Proof
  simp[cg_perm_ok_def,EVERY_MEM,MEM_COUNT_LIST] >>
  metis_tac[PERM_ALL_DISTINCT,ALL_DISTINCT_PERM,PERM_MEM_EQ,
            all_distinct_count_list,MEM_COUNT_LIST]
QED

Theorem cg_transfer_exact:
  cg_transfer gen left right <=>
    cg_consent left = cg_consent right /\
    (!u. MEM u (cg_targets left) ==>
         ?v p. MEM v (cg_targets right) /\ MEM (CGEdge u v p) gen) /\
    (!v. MEM v (cg_targets right) ==>
         ?u p. MEM u (cg_targets left) /\ MEM (CGEdge u v p) gen)
Proof
  simp[cg_transfer_def,EVERY_MEM,EXISTS_MEM] >>
  metis_tac[cg_row_kind,cg_src_def,cg_dst_def]
QED

(* The executable row test is equivalent to the usual transition-preserving
   bijection, with a two-sided successor witness for every indexed move. *)
Theorem cg_row_exact:
  cg_row_ok states gen (CGEdge s t p) <=>
    s < LENGTH states /\ t < LENGTH states /\
    cg_kind (EL s states) = cg_kind (EL t states) /\
    cg_safe (EL s states) = cg_safe (EL t states) /\
    cg_perm_ok (LENGTH (cg_moves (EL s states))) (LENGTH (cg_moves (EL t states))) p /\
    !a. a < LENGTH p ==>
      cg_transfer gen (EL a (cg_moves (EL s states)))
                      (EL (EL a p) (cg_moves (EL t states)))
Proof
  Cases_on `s < LENGTH states` >> simp[cg_row_ok_def,cg_nth_el] >>
  Cases_on `t < LENGTH states` >> simp[cg_nth_el,EVERY_MEM,MEM_COUNT_LIST] >>
  Cases_on `cg_perm_ok (LENGTH (cg_moves (EL s states))) (LENGTH (cg_moves (EL t states))) p` >>
  simp[] >> fs[cg_perm_exact] >> simp[cg_nth_el]
QED

Theorem cg_valid_row:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
  cg_row_ok states gen (CGEdge s t p)
Proof
  simp[cg_wellformed_def,cg_generator_ok_def,EVERY_MEM] >> metis_tac[]
QED

Theorem cg_row_bounds:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
    s < LENGTH states /\ t < LENGTH states
Proof metis_tac[cg_valid_row,cg_row_exact]
QED

Theorem cg_row_labels:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
    cg_kind (EL s states) = cg_kind (EL t states) /\
    cg_safe (EL s states) = cg_safe (EL t states)
Proof metis_tac[cg_valid_row,cg_row_exact]
QED

Theorem cg_row_permutation:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
    LENGTH p = LENGTH (cg_moves (EL s states)) /\
    (!a. a < LENGTH p ==> EL a p < LENGTH (cg_moves (EL t states))) /\
    (!b. b < LENGTH (cg_moves (EL t states)) ==> ?a. a < LENGTH p /\ EL a p = b) /\
    (!a b. a < LENGTH p /\ b < LENGTH p ==> (EL a p = EL b p <=> a = b))
Proof metis_tac[cg_valid_row,cg_row_exact,cg_perm_exact]
QED

Theorem cg_row_transfer:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen /\
  a < LENGTH p ==>
    cg_transfer gen (EL a (cg_moves (EL s states)))
                    (EL (EL a p) (cg_moves (EL t states)))
Proof metis_tac[cg_valid_row,cg_row_exact]
QED

Theorem cg_slot_edge:
  MEM gen charts /\ MEM (CGEdge s t p) gen /\ a < LENGTH p ==>
  MEM (s * cg_width states + a,t * cg_width states + EL a p) (cg_edges states charts)
Proof
  rw[cg_edges_exact] >> metis_tac[]
QED

