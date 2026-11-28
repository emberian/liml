Theory presentedClockWire
Ancestors presentedClockObservation integer rich_list list option pair arithmetic
(* Python's signed wire addresses are one-based. The internal chronological
   word uses zero-based generator indices, with the direction in the first
   component. A roster can restrict the allowed indices further. *)
Definition pcw_letter_def:
  pcw_letter (forward,g:num) = if forward then &(SUC g) else -&(SUC g):int
End

Definition pcw_read_def:
  pcw_read names (z:int) =
    if z = 0 \/ ~MEM (PRE (Num z)) names then NONE
    else SOME (0 < z, PRE (Num z))
End

Theorem pcw_read_exact:
  pcw_read names z = SOME (b,g) <=> MEM g names /\ z = pcw_letter (b,g)
Proof
  Cases_on `z` >> TRY (Cases_on `n`) >> Cases_on `b` >> rw[pcw_read_def,pcw_letter_def] >> gvs[] >> metis_tac[]
QED

Theorem pcw_read_reject:
  pcw_read names z = NONE <=> z = 0 \/ ~MEM (PRE (Num z)) names
Proof rw[pcw_read_def]
QED

Definition pcw_encode_def:
  pcw_encode w = MAP pcw_letter w
End

Definition pcw_decode_def:
  pcw_decode names raw = OPT_MMAP (pcw_read names) raw
End

Triviality pcw_mmap:
  (!r s. get r = SOME s <=> valid s /\ r = put s) ==>
  !raw w. OPT_MMAP get raw = SOME w <=> EVERY valid w /\ raw = MAP put w
Proof
  strip_tac >> Induct >> Cases_on `w` >> simp[OPTION_BIND_SOME] >> metis_tac[]
QED

Theorem pcw_decode_exact:
  !raw w. pcw_decode names raw = SOME w <=>
          pco_legal names w /\ raw = pcw_encode w
Proof
  PURE_REWRITE_TAC[pcw_decode_def,pco_legal_def,pcw_encode_def] >>
  irule pcw_mmap >> gen_tac >> Cases >> simp[pcw_read_exact]
QED

Theorem pcw_word_reject:
  pcw_decode names raw = NONE <=>
    EXISTS (λz. z = 0 \/ ~MEM (PRE (Num z)) names) raw
Proof
  Induct_on `raw` >> simp[pcw_decode_def] >> gen_tac >>
  Cases_on `h = 0` >> Cases_on `MEM (PRE (Num h)) names` >>
  Cases_on `OPT_MMAP (pcw_read names) raw` >> gvs[pcw_decode_def,pcw_read_def]
QED

Theorem pcw_native_bounds:
  pcw_read (COUNT_LIST n) z = NONE <=> Num z = 0 \/ n < Num z
Proof simp[pcw_read_reject,MEM_COUNT_LIST] >> Cases_on `z` >> simp[] >> decide_tac
QED

Definition pcw_cell_def:
  pcw_cell names (r,p,raw,rev) =
    OPTION_MAP (λsuffix. PCOStep r p suffix rev) (pcw_decode names raw)
End
Definition pcw_put_cell_def:
  pcw_put_cell (PCOStep r pivot suffix rev) = (r,pivot,pcw_encode suffix,rev)
End
Definition pcw_valid_cell_def:
  pcw_valid_cell names (PCOStep r pivot suffix rev) <=> pco_legal names suffix
End
Definition pcw_wire_check_def:
  pcw_wire_check ps ns f g rs x raw =
    OPTION_BIND (OPT_MMAP (pcw_cell ns) raw) (pco_check ps ns f g rs x)
End
Definition pcw_verify_def:
  pcw_verify ps ns f g rs x y raw <=>
    MEM x ps /\ MEM y ps /\ pcw_wire_check ps ns f g rs x raw = SOME y
End
Theorem pcw_cell_exact:
  pcw_cell ns raw = SOME s <=> pcw_valid_cell ns s /\ raw = pcw_put_cell s
Proof
  PairCases_on `raw` >> Cases_on `s` >>
  simp[pcw_cell_def,pcw_put_cell_def,pcw_valid_cell_def,OPTION_MAP_EQ_SOME,
       pcw_decode_exact,pco_legal_def] >> metis_tac[]
QED
Theorem pcw_chain_exact:
  !raw cs. OPT_MMAP (pcw_cell ns) raw = SOME cs <=>
           EVERY (pcw_valid_cell ns) cs /\ raw = MAP pcw_put_cell cs
Proof irule pcw_mmap >> simp[pcw_cell_exact]
QED
Theorem pcw_wire_exact:
  pcw_wire_check ps ns f g rs x raw = SOME y <=>
  ?cs. raw = MAP pcw_put_cell cs /\ EVERY (pcw_valid_cell ns) cs /\
       pco_check ps ns f g rs x cs = SOME y
Proof simp[pcw_wire_check_def,OPTION_BIND_SOME,pcw_chain_exact] >> metis_tac[]
QED

Triviality pcw_used_cell:
  pco_endpoints ps ns f g rs s = SOME (x,y) ==> pcw_valid_cell ns s
Proof
  Cases_on `s` >> rw[pcw_valid_cell_def,pco_endpoints_def] >>
  fs[AllCaseEqs()]
QED
Triviality pcw_used:
  !cs x y. pco_check ps ns f g rs x cs = SOME y ==> EVERY (pcw_valid_cell ns) cs
Proof Induct >> simp[pco_cons] >> metis_tac[pcw_used_cell]
QED
Theorem pcw_verify_related:
  (?raw. pcw_verify ps ns f g rs x y raw) <=>
  MEM x ps /\ MEM y ps /\ pco_related ps ns f g rs x y
Proof
  simp[pcw_verify_def,pcw_wire_exact,pco_related_def] >> metis_tac[pcw_used]
QED

(* The presentation has the same signed words in its equation table as
   the certificate has in its suffixes. The public relation number is
   the unshifted index into this table. *)
Definition pcw_relation_def:
  pcw_relation ns (l,r) = OPTION_BIND (pcw_decode ns l) (λu.
    OPTION_MAP (λv. (u,v)) (pcw_decode ns r))
End
Definition pcw_put_relation_def:
  pcw_put_relation (u,v) = (pcw_encode u,pcw_encode v)
End
Definition pcw_valid_relation_def:
  pcw_valid_relation ns (u,v) <=> pco_legal ns u /\ pco_legal ns v
End
Theorem pcw_relations_exact:
  !raw rs. OPT_MMAP (pcw_relation ns) raw = SOME rs <=>
    EVERY (pcw_valid_relation ns) rs /\ raw = MAP pcw_put_relation rs
Proof
  irule pcw_mmap >> Cases >> Cases >>
  simp[pcw_relation_def,pcw_put_relation_def,pcw_valid_relation_def,
       OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,pcw_decode_exact] >> metis_tac[]
QED
Definition pcw_presented_verify_def:
  pcw_presented_verify ps ns f g eqs x y cells <=>
    case OPT_MMAP (pcw_relation ns) eqs of
      NONE => F | SOME rs => pcw_verify ps ns f g rs x y cells
End
Triviality pcw_presented_ok:
  pcw_presented_verify ps ns f g eqs x y cells <=>
  ?rs. OPT_MMAP (pcw_relation ns) eqs = SOME rs /\ pcw_verify ps ns f g rs x y cells
Proof Cases_on `OPT_MMAP (pcw_relation ns) eqs` >> simp[pcw_presented_verify_def]
QED
Theorem pcw_presented_verify_exact:
  (?raw. pcw_presented_verify ps ns f g eqs x y raw) <=>
  MEM x ps /\ MEM y ps /\
  ?rs. eqs = MAP pcw_put_relation rs /\ EVERY (pcw_valid_relation ns) rs /\
       pco_related ps ns f g rs x y
Proof
  simp[pcw_presented_ok,pcw_relations_exact] >> metis_tac[pcw_verify_related]
QED

(* The native occurrence numbers 0..3 carry a four-cycle. The added
   relator is e = tick·tick. The chart keeps exactly the low bit. *)
Definition pcw4_pos_def: pcw4_pos (g:num) (x:num) = (x+1) MOD 4
End
Definition pcw4_neg_def: pcw4_neg (g:num) (x:num) = (x+3) MOD 4
End
Definition pcw4_rels_def:
  pcw4_rels = [([],[(T,0n);(T,0)])]
End
Definition pcw4_same_def:
  pcw4_same x y <=>
    MEM x [0n;1;2;3] /\ MEM y [0;1;2;3] /\ x MOD 2 = y MOD 2
End

Theorem pcw4_actions:
  pco_wf [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels
Proof
  rw[pco_wf_def,pcw4_rels_def,pco_legal_def] >>
  gvs[pcw4_pos_def,pcw4_neg_def]
QED

Triviality pcw4_letter:
  pcw4_same x y ==>
  pcw4_same (pco_letter pcw4_pos pcw4_neg s x)
            (pco_letter pcw4_pos pcw4_neg s y)
Proof
  PairCases_on `s` >> Cases_on `s0` >>
  rw[pcw4_same_def] >> gvs[pco_letter_def,pcw4_pos_def,pcw4_neg_def]
QED
Triviality pcw4_word:
  !w x y. pcw4_same x y ==>
    pcw4_same (pco_word pcw4_pos pcw4_neg w x)
              (pco_word pcw4_pos pcw4_neg w y)
Proof Induct >> simp[pco_word_def] >> metis_tac[pcw4_letter]
QED

Triviality pcw4_two:
  pco_word pcw4_pos pcw4_neg w 0 MOD 2 = pco_word pcw4_pos pcw4_neg w 2 MOD 2 /\
  pco_word pcw4_pos pcw4_neg w 1 MOD 2 = pco_word pcw4_pos pcw4_neg w 3 MOD 2
Proof
  mp_tac (Q.SPECL [`w`,`0`,`2`] pcw4_word) >>
  mp_tac (Q.SPECL [`w`,`1`,`3`] pcw4_word) >> simp[pcw4_same_def]
QED

Triviality pcw4_ends:
  pco_endpoints [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels s = SOME (x,y) ==>
  x MOD 2 = y MOD 2
Proof
  Cases_on `s` >> Cases_on `b` >>
  rw[pco_endpoints_def,pcw4_rels_def,pco_legal_def,LET_THM] >>
  gvs[pco_word_def,pco_letter_def,pcw4_pos_def] >> metis_tac[pcw4_two]
QED

Triviality pcw4_check_parity:
  !cells x y. pco_check [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels x cells = SOME y ==>
              x MOD 2 = y MOD 2
Proof Induct >> simp[pco_check_def,pco_cons] >> metis_tac[pcw4_ends]
QED

Theorem pcw4_quotient:
  MEM x [0n;1;2;3] /\ MEM y [0n;1;2;3] ==>
  (pco_related [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels x y <=> x MOD 2 = y MOD 2)
Proof
  strip_tac >> simp[pco_related_def] >> eq_tac >- metis_tac[pcw4_check_parity] >>
  strip_tac >> Cases_on `x=y`
  >- (qexists_tac `[]` >> simp[pco_check_def]) >>
  qexists_tac `[PCOStep 0 x [] F]` >>
  fs[] >> gvs[] >> EVAL_TAC
QED

Theorem pcw4_uplink:
  pcw_wire_check [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels 1
    [(0,0,[1],F)] = SOME 3 /\
  pcw_wire_check [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels 1
    [(0,0,[],F)] = NONE /\
  pcw_wire_check [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels 3
    [(0,0,[1],T)] = SOME 1 /\
  pcw_wire_check [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels 1
    [(1,0,[1],F)] = NONE
Proof EVAL_TAC >> simp[] >> EVAL_TAC
QED

Theorem pcw4_signed_wire:
  pcw_presented_verify [0n;1;2;3] [0n] pcw4_pos pcw4_neg [([],[1;1])]
    3 1 [(0,0,[-1],F)] /\
  ~pcw_presented_verify [0n;1;2;3] [0n] pcw4_pos pcw4_neg [([],[1;1])]
    3 1 [(0,0,[-2],F)] /\
  ~pcw_presented_verify [0n;1;2;3] [0n] pcw4_pos pcw4_neg [([],[0])]
    1 1 []
Proof EVAL_TAC >> simp[] >> EVAL_TAC >> simp[] >> EVAL_TAC
QED

(* Compare the identity uplink before/after adding the single equation.
   "At occurrence 1" was a legal observation on the original cycle. *)
Triviality pcw_empty_eq:
  pco_related ps ns f g [] x y <=> x = y
Proof
  simp[pco_related_def] >> eq_tac
  >- (strip_tac >> Cases_on `cells` >> fs[pco_check_def] >>
      Cases_on `h` >> fs[pco_endpoints_def]) >>
  strip_tac >> qexists_tac `[]` >> simp[pco_check_def]
QED
Theorem pcw4_observations:
  (!x y. pco_related [0n;1;2;3] [0n] pcw4_pos pcw4_neg [] x y ==>
         ((x=1) <=> (y=1))) /\
  ~(!x y. pco_related [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels x y ==>
          ((x=1) <=> (y=1))) /\
  (!x y. pco_related [0n;1;2;3] [0n] pcw4_pos pcw4_neg pcw4_rels x y ==>
         x MOD 2 = y MOD 2)
Proof
  simp[pcw_empty_eq] >> conj_tac
  >- (qexists_tac `1` >> qexists_tac `3` >> simp[pcw4_quotient]) >>
  simp[pco_related_def] >> metis_tac[pcw4_check_parity]
QED

(* On three occurrences a and b are noncommuting involutions. The
   equation e = a preserves the observation "here is 2" at every bare
   pivot. Applying the same single b afterward distinguishes 0 from 2. *)
Definition pcw3_act_def:
  pcw3_act (g:num) (x:num) =
    if g = 0 then (if x=0 then 1 else if x=1 then 0 else x)
    else (if x=1 then 2 else if x=2 then 1 else x)
End
Definition pcw3_rels_def: pcw3_rels = [([],[(T,0n)])]
End
Theorem pcw3_actions:
  pco_wf [0n;1;2] [0n;1] pcw3_act pcw3_act pcw3_rels
Proof rw[pco_wf_def,pcw3_rels_def,pco_legal_def] >> gvs[pcw3_act_def]
QED
Theorem pcw3_not_commutative:
  pco_word pcw3_act pcw3_act [(T,0);(T,1)] 0 = 2 /\
  pco_word pcw3_act pcw3_act [(T,1);(T,0)] 0 = 1
Proof EVAL_TAC >> simp[] >> EVAL_TAC
QED
Theorem pcw3_bare:
  !x. MEM x [0n;1;2] ==>
    ((pco_word pcw3_act pcw3_act [] x = 2) <=>
     (pco_word pcw3_act pcw3_act [(T,0)] x = 2))
Proof rw[] >> EVAL_TAC
QED
Theorem pcw3_suffix:
  pcw_wire_check [0n;1;2] [0n;1] pcw3_act pcw3_act pcw3_rels 0
    [(0,0,[2],F)] = SOME 2 /\
  ~(!x y. pco_related [0n;1;2] [0n;1] pcw3_act pcw3_act pcw3_rels x y ==>
          ((x=2) <=> (y=2)))
Proof
  conj_tac >- (EVAL_TAC >> simp[] >> EVAL_TAC) >>
  strip_tac >> first_x_assum (qspecl_then [`0`,`2`] mp_tac) >>
  simp[pco_related_def] >> qexists_tac `[PCOStep 0 0 [(T,1)] F]` >> EVAL_TAC
QED
