Theory interactionResidentPortable
Ancestors interactionResidentCodec interactionResidentWords interactionResidentParts
          interactionResidentLaws interactionResident list option pair arithmetic

Theorem rrc_entry_append:
  !inner pc. rrc_entry pc (inner ++ outer) = rrc_entry (rrc_entry pc inner) outer
Proof Induct >> simp[rrc_entry_def]
QED

Triviality rrc_install_valid:
  !stack code mounted. rr_install code stack = SOME mounted ==> rr_valid mounted
Proof
  Induct >> simp[rr_install_def] >> rw[] >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem rrc_entry_bound:
  !stack code pc mounted. pc < LENGTH code /\ rr_install code stack = SOME mounted ==>
     rrc_entry pc stack < LENGTH mounted
Proof
  Induct >> simp[rrc_entry_def,rr_install_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  fs[rr_mount_def,AllCaseEqs()] >> gvs[] >>
  first_x_assum irule >> qexists_tac `rr_compile code h` >>
  simp[rr_compile_length] >> fs[rr_mountable_def] >>
  `0 < LENGTH h` by (Cases_on `h` >> gvs[]) >> metis_tac[rr_rank_bound,ADD_0,MULT_COMM]
QED

(* A loaded image always opens at the compiled joint state. A fresh
   load at an arbitrary source address preserves that source coordinate. *)
Theorem rrc_load_opens:
  rrc_wire (1::pc::ws) = 1::joint::out ==>
    ?code stack mounted port. ws = iwr_code code ++ iwr_stack stack /\
      rr_install code stack = SOME mounted /\ joint = rrc_entry pc stack /\
      out = iwr_code mounted /\ rrc_wire (2::joint::out) = 1::iwr_port port
Proof
  simp[rrc_load_exact,rrc_show_exact] >> rpt strip_tac >> gvs[] >>
  imp_res_tac rrc_entry_bound >> imp_res_tac rrc_install_valid >>
  `?row. oEL (rrc_entry pc stack) mounted = SOME row` by
    simp[oEL_THM] >>
  metis_tac[rr_offer_def,OPTION_MAP_DEF]
QED

(* The worker's refusal condition can be checked directly against the
   visible offer. Its successor PC and render are jointly determined. *)
Theorem rrc_admits_visible:
  rr_valid code /\ rr_offer code pc = SOME port ==>
  (rrc_wire (3::pc::(iwr_code code ++ iwr_msg msg)) <> [] <=> rr_accepts port msg)
Proof
  strip_tac >> simp[rrc_wire_def] >>
  qspecl_then [`(code,msg)`,`rrc_step pc`] mp_tac
    (Q.GENL [`v`,`run`] (MATCH_MP rrc_whole_round
      (MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_msg_exact)))) >>
  simp[iwr_pair_def] >> disch_then SUBST1_TAC >>
  gvs[rr_offer_def,OPTION_MAP_EQ_SOME] >>
  simp[rrc_step_def,rr_advance_def,GSYM rr_admission_exact] >>
  Cases_on `rr_reply z msg` >> gvs[] >>
  `rr_advance code pc msg = SOME x` by simp[rr_advance_def] >>
  imp_res_tac rr_advance_bound >> simp[rr_offer_def,oEL_THM]
QED

Triviality rrc_invalid_install:
  ~rr_valid code ==> rr_install code stack = NONE
Proof Cases_on `stack` >> simp[rr_install_def,rr_mount_def,rr_mountable_def]
QED

Theorem rrc_install_append:
  !inner code. rr_install code (inner ++ outer) =
    OPTION_BIND (rr_install code inner) (λmid. rr_install mid outer)
Proof
  Induct >> simp[rr_install_def] >> rpt gen_tac
  >- (rw[] >> simp[rrc_invalid_install]) >>
  Cases_on `rr_mount code h` >> simp[]
QED

Triviality rrc_load_round:
  rrc_wire (1::pc::(iwr_code code ++ iwr_stack stack)) = rrc_load pc (code,stack)
Proof
  simp[rrc_wire_def] >>
  qspecl_then [`(code,stack)`,`rrc_load pc`] mp_tac
    (Q.GENL [`v`,`run`] (MATCH_MP rrc_whole_round
      (MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_stack_exact)))) >>
  simp[iwr_pair_def]
QED

(* After any successful first installation, mounting the outer stack on
   the returned checkpoint gives exactly the one-shot machine and address,
   including the case in which the outer installation refuses. *)
Theorem rrc_load_composes:
  rrc_wire (1::pc::(iwr_code code ++ iwr_stack inner)) = 1::joint::mountedWords ==>
    rrc_wire (1::joint::(mountedWords ++ iwr_stack outer)) =
    rrc_wire (1::pc::(iwr_code code ++ iwr_stack (inner ++ outer)))
Proof
  pure_rewrite_tac[rrc_load_round] >> simp[rrc_load_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> imp_res_tac rrc_entry_bound >>
  Cases_on `rr_install mounted outer` >>
  simp[rrc_load_round,rrc_load_def,rrc_install_append,rrc_entry_append]
QED
