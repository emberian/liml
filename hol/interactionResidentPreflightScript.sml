Theory interactionResidentPreflight
Ancestors interactionResident interactionResidentLaws interactionResidentMount interactionResidentStack arithmetic list alist option pair

(* A resident may keep private destinations inside its nodes. Interface
   admission sees only the offered name, constructor tags and field schema. *)
Definition irp_ready_def:
  irp_ready width (RRPort name event schema) table <=>
    ALL_DISTINCT (MAP FST table) /\
    case ALOOKUP table name of NONE => F | SOME (RRView outer routes) =>
      ALL_DISTINCT (MAP FST routes) /\
      EVERY (λ(k,tag,nextw). IS_SOME (ALOOKUP schema tag) /\ nextw < width) routes
End

Theorem irp_ready_signature:
  irp_ready width (rr_signature node) table = rr_pair_ok width node table
Proof
  Cases_on `node` >> simp[irp_ready_def,rr_pair_ok_def,rr_signature_def,rr_name_def] >>
  Cases_on `ALOOKUP table n` >> simp[] >> Cases_on `x` >>
  simp[rr_compatible_def,rr_schema_lookup,IS_SOME_MAP]
QED

Theorem irp_signature_private:
  rr_signature (irm_private port) = port
Proof
  Cases_on `port` >> simp[rr_signature_def,irm_private_def,MAP_MAP_o,combinTheory.o_DEF] >>
  Induct_on `l` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[]
QED

Theorem irp_private_ready:
  rr_pair_ok width (irm_private port) row = irp_ready width port row
Proof
  metis_tac[irp_signature_private,irp_ready_signature]
QED

Definition irs_layer_ready_def:
  irs_layer_ready code ws w <=>
    w <> [] /\ !s. irs_good (LENGTH code) ws s ==> !row. MEM row w ==>
      ?port. irs_get code ws s = SOME port /\ irp_ready (LENGTH w) port row
End

Definition irs_wellformed_def:
  (irs_wellformed code [] <=> rr_valid code) /\
  (irs_wellformed code (w::ws) <=> irs_wellformed code ws /\ irs_layer_ready code ws w)
End

Triviality irp_valid_result:
  !ws code dest. rr_install code ws = SOME dest ==> rr_valid dest
Proof
  Induct >> simp[rr_install_def,rr_mount_def] >> metis_tac[]
QED

Triviality irp_offer_at:
  rr_install code (REVERSE ws) = SOME dest /\ irs_good (LENGTH code) ws s ==>
  irs_rank ws s < LENGTH dest /\
  irs_get code ws s = SOME (rr_signature (EL (irs_rank ws s) dest))
Proof
  strip_tac >> drule irs_stack_induct >> simp[irm_implements_def] >> strip_tac >>
  first_x_assum drule >> simp[rr_offer_def,oEL_THM]
QED

(* Covers the full address space. States unreachable from PC zero still
   contribute to preflight, just as they do in the flattened product. *)
Theorem irs_interface_range:
  rr_install code (REVERSE ws) = SOME dest ==>
  ((?s. irs_good (LENGTH code) ws s /\ irs_get code ws s = SOME port) <=>
   ?node. MEM node dest /\ port = rr_signature node)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (drule_all irp_offer_at >> strip_tac >> gvs[] >> metis_tac[MEM_EL]) >>
  fs[MEM_EL] >> gvs[] >>
  `n < irs_size (LENGTH code) ws` by metis_tac[irs_install_size] >>
  drule irs_rank_decode >> strip_tac >> qexists_tac `irs_decode ws n` >>
  simp[] >> metis_tac[irp_offer_at]
QED

Theorem irs_layer_ready_exact:
  rr_install code (REVERSE ws) = SOME dest ==>
  (irs_layer_ready code ws w <=> rr_mountable dest w)
Proof
  strip_tac >> drule irp_valid_result >> strip_tac >>
  simp[irs_layer_ready_def,rr_mountable_def,EVERY_MEM] >>
  eq_tac >> strip_tac >> simp[] >> rpt gen_tac >> strip_tac
  >- (`?s. irs_good (LENGTH code) ws s /\ irs_get code ws s = SOME (rr_signature n)`
         by metis_tac[irs_interface_range] >>
      metis_tac[irp_ready_signature,SOME_11]) >>
  drule_all irp_offer_at >> strip_tac >> simp[irp_ready_signature] >>
  metis_tac[MEM_EL]
QED

Theorem irs_preflight_exact:
  !ws. IS_SOME (rr_install code (REVERSE ws)) <=> irs_wellformed code ws
Proof
  Induct >> simp[irs_wellformed_def,rr_install_def] >- rw[] >>
  gen_tac >> pure_rewrite_tac[irs_install_append] >>
  Cases_on `rr_install code (REVERSE ws)` >> gvs[rr_install_def,rr_mount_def] >>
  Cases_on `rr_mountable x h` >> gvs[rr_compile_valid] >> metis_tac[irs_layer_ready_exact]
QED
(* First failure in a half-open range. The payload can itself be the
   certificate produced by an inner scan. Stop at the first match. *)
Definition irp_scan_def:
  irp_scan 0 start f = NONE /\
  irp_scan (SUC n) start f =
    case f start of NONE => irp_scan n (SUC start) f | SOME a => SOME (start,a)
End

Triviality irp_range:
  (!j. i <= j /\ j < i + SUC n ==> p j) <=>
    p i /\ !j. SUC i <= j /\ j < SUC i + n ==> p j
Proof
  ‘!j:num. i <= j /\ j < i + SUC n <=>
      j = i \/ SUC i <= j /\ j < SUC i + n’ by decide_tac >>
  simp[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem irp_scan_none:
  !n i. irp_scan n i f = NONE <=> !j. i <= j /\ j < i+n ==> f j = NONE
Proof
  Induct >- simp[irp_scan_def] >>
  gen_tac >> pure_rewrite_tac[irp_scan_def] >>
  mp_tac (Q.INST [‘p’ |-> ‘λj. f j = NONE’] irp_range) >>
  Cases_on ‘f i’ >> simp[]
QED

Triviality irp_prefix:
  i < j ==> ((!l. i <= l /\ l < j ==> f l = NONE) <=>
             f i = NONE /\ !l. SUC i <= l /\ l < j ==> f l = NONE)
Proof
  strip_tac >>
  ‘!l:num. i <= l /\ l < j <=> l = i \/ SUC i <= l /\ l < j’ by decide_tac >>
  simp[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem irp_scan_some:
  !n i. irp_scan n i f = SOME(j,a) <=>
    i <= j /\ j < i+n /\ f j = SOME a /\
    !l. i <= l /\ l < j ==> f l = NONE
Proof
  Induct >- (simp[irp_scan_def] >> metis_tac[NOT_LESS]) >>
  gen_tac >> Cases_on ‘i < j’
  >- (Cases_on ‘f i’ >> simp[irp_scan_def,irp_prefix,ADD_CLAUSES] >>
      asm_simp_tac arith_ss []) >>
  Cases_on ‘i = j’ >> gvs[] >> Cases_on ‘f i’ >> simp[irp_scan_def] >>
  asm_simp_tac arith_ss []
QED

(* ws is outside-in. The source semantics obtains an offer from the decoded
   process and its private counters; it never materialises their product. *)
Definition irp_ok_def:
  irp_ok code ws w s q =
    case irs_get code ws s of NONE => F | SOME port =>
      irp_ready (LENGTH w) port (EL q w)
End

Definition irp_check_def:
  irp_check code ws w =
    OPTION_MAP (λ(k,q,b). (k,q))
      (irp_scan (irs_size (LENGTH code) ws) 0 (λk.
        irp_scan (LENGTH w) 0 (λq.
          if irp_ok code ws w (irs_decode ws k) q then NONE else SOME T)))
End

Theorem irp_no_fault:
  irp_check code ws w = NONE <=>
    !k q. k < irs_size (LENGTH code) ws /\ q < LENGTH w ==>
          irp_ok code ws w (irs_decode ws k) q
Proof
  simp[irp_check_def,irp_scan_none] >> metis_tac[]
QED

Theorem irp_first_fault:
  irp_check code ws w = SOME(k,q) <=>
    k < irs_size (LENGTH code) ws /\ q < LENGTH w /\
    ~irp_ok code ws w (irs_decode ws k) q /\
    (!i j. i < k /\ j < LENGTH w ==> irp_ok code ws w (irs_decode ws i) j) /\
    (!j. j < q ==> irp_ok code ws w (irs_decode ws k) j)
Proof
  simp[irp_check_def,OPTION_MAP_EQ_SOME,EXISTS_PROD,irp_scan_some,irp_scan_none] >>
  Cases_on ‘irp_ok code ws w (irs_decode ws k) q’ >> simp[] >> metis_tac[]
QED

Theorem irp_installed:
  rr_install code (REVERSE ws) = SOME dest ==>
  (irp_check code ws w = NONE <=>
    !s q. irs_good (LENGTH code) ws s /\ q < LENGTH w ==> irp_ok code ws w s q)
Proof
  strip_tac >>
  ‘LENGTH dest = irs_size (LENGTH code) ws’ by metis_tac[irs_install_size] >>
  drule irs_stack_induct >> rewrite_tac[irm_implements_def] >> strip_tac >>
  rewrite_tac[irp_no_fault] >> eq_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (Cases_on ‘s’ >>
      ‘irs_rank ws (q',r) < irs_size (LENGTH code) ws’ by metis_tac[] >>
      metis_tac[irs_decode_rank]) >>
  metis_tac[irs_rank_decode]
QED

Triviality irp_port:
  irp_ok code ws w s q <=>
   ?port. irs_get code ws s = SOME port /\ irp_ready (LENGTH w) port (EL q w)
Proof Cases_on ‘irs_get code ws s’ >> simp[irp_ok_def]
QED

Theorem irp_ready_check:
  rr_install code (REVERSE ws) = SOME dest ==>
  (irs_layer_ready code ws w <=> w <> [] /\ irp_check code ws w = NONE)
Proof
  strip_tac >> drule irp_installed >> disch_then (qspec_then ‘w’ assume_tac) >>
  simp[irs_layer_ready_def,irp_port,MEM_EL] >> metis_tac[]
QED

(* Index layers in installation order, starting at zero next to the base.
   Recover the private tuple at the failing inner address before reporting
   it to the caller. Empty wires and malformed base programs fail earlier. *)
Datatype:
  irp_issue = IRPBase | IRPEmpty num | IRPRow num (num # num list) num
End

Definition irp_inspect_def:
  irp_inspect code [] = (if rr_valid code then NONE else SOME IRPBase) /\
  irp_inspect code (w::ws) =
    case irp_inspect code ws of SOME issue => SOME issue | NONE =>
      if w = [] then SOME (IRPEmpty (LENGTH ws)) else
      OPTION_MAP (λ(k,q). IRPRow (LENGTH ws) (irs_flip (irs_decode ws k)) q)
                 (irp_check code ws w)
End

Theorem irp_inspect_exact:
  !ws. irp_inspect code ws = NONE <=> irs_wellformed code ws
Proof
  Induct >- (simp[irp_inspect_def,irs_wellformed_def] >> rw[]) >>
  gen_tac >> simp[irp_inspect_def,irs_wellformed_def] >>
  Cases_on `irp_inspect code ws` >> gvs[] >>
  `IS_SOME (rr_install code (REVERSE ws))` by metis_tac[irs_preflight_exact] >>
  Cases_on `rr_install code (REVERSE ws)` >> gvs[] >>
  drule irp_ready_check >> disch_then (qspec_then `h` mp_tac) >>
  Cases_on `h = []` >> simp[]
QED

Theorem irp_diagnose_install:
  irp_inspect code (REVERSE installed) = NONE <=> IS_SOME (rr_install code installed)
Proof simp[irp_inspect_exact,GSYM irs_preflight_exact]
QED

Theorem irp_earlier_failure:
  !later. irp_inspect code ws = SOME issue ==> irp_inspect code (later ++ ws) = SOME issue
Proof Induct >> simp[irp_inspect_def]
QED

Theorem irp_row_witness:
  !ws. irp_inspect code ws = SOME (IRPRow layer state q) <=>
    ?inner w later k. ws = later ++ (w::inner) /\ layer = LENGTH inner /\
      irs_wellformed code inner /\ w <> [] /\ irp_check code inner w = SOME (k,q) /\
      state = irs_flip (irs_decode inner k)
Proof
  gen_tac >> reverse eq_tac
  >- (strip_tac >> qpat_x_assum `ws = _` SUBST1_TAC >> irule irp_earlier_failure >>
      `irp_inspect code inner = NONE` by metis_tac[irp_inspect_exact] >> simp[irp_inspect_def]) >>
  Induct_on `ws` >- (simp[irp_inspect_def] >> rw[]) >> gen_tac >>
  simp[irp_inspect_def] >> Cases_on `irp_inspect code ws` >> simp[]
  >- (rw[] >> Cases_on `irp_check code ws h` >> gvs[] >> PairCases_on `x` >> gvs[] >>
      qexistsl_tac [`ws`,`h`,`[]`,`x0`] >> simp[] >> metis_tac[irp_inspect_exact]) >>
  strip_tac >> gvs[] >> qexistsl_tac [`inner`,`w`,`h::later`,`k`] >> simp[]
QED
