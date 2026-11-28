Theory interactionResidentPreflight
Ancestors interactionResident interactionResidentLaws interactionResidentMount interactionResidentStack list alist option pair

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
