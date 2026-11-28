Theory observationPrivateController
Ancestors observationPrivateMenu observationJointController observationJointDialogue
          frontierClosure list pair option arithmetic

(* Each world owns its control, its offered commands, and its update. A
   synchronized edge exists only after both worlds accepted the same name
   and produced the same reply. Each side advances its own private state. *)
Datatype:
  opc_machine = <| opc_menu : 'a -> 'b list;
                   opc_read : 'a -> 'b -> 'c;
                   opc_finish : 'a -> 'd;
                   opc_next : 'a -> 'b -> 'c -> 'a |>
End
Definition opc_shared_def:
  opc_shared l r (x,y) =
    FILTER (λq. MEM q (r.opc_menu y) /\ l.opc_read x q = r.opc_read y q) (l.opc_menu x)
End
Definition opc_step_def:
  opc_step l r (x,y) q = (l.opc_next x q (l.opc_read x q),r.opc_next y q (r.opc_read y q))
End
Definition opc_local_def:
  opc_local l r (x,y) <=>
    l.opc_finish x = r.opc_finish y /\
    opm_includes (r.opc_menu y) (l.opc_menu x) /\
    EVERY (λq. MEM q (r.opc_menu y) /\ l.opc_read x q = r.opc_read y q) (l.opc_menu x)
End
Definition opc_safe_def:
  opc_safe 0 l r p = (l.opc_finish (FST p) = r.opc_finish (SND p)) /\
  opc_safe (SUC n) l r p =
    (opc_local l r p /\ EVERY (λq. opc_safe n l r (opc_step l r p q)) (opc_shared l r p))
End
Theorem opc_specialize:
  !n h. opm_same n (l.opc_menu o ojs_pc l.opc_next x)
                   (l.opc_read o ojs_pc l.opc_next x)
                   (l.opc_finish o ojs_pc l.opc_next x)
                   (r.opc_menu o ojs_pc r.opc_next y)
                   (r.opc_read o ojs_pc r.opc_next y)
                   (r.opc_finish o ojs_pc r.opc_next y) h =
        opc_safe n l r (ojs_pc l.opc_next x h,ojs_pc r.opc_next y h)
Proof
  Induct >> simp[opm_same_def,opc_safe_def,opc_local_def,opc_shared_def,
    opc_step_def,combinTheory.o_DEF,ojs_snoc,EVERY_MEM,MEM_FILTER] >>
  metis_tac[]
QED

Definition opc_rules_def:
  opc_rules states l r = FLAT (MAP (λp. MAP (λq. ([p],opc_step l r p q))
                                         (opc_shared l r p)) states)
End
Definition opc_roster_def:
  opc_roster states l r <=>
    !p q. MEM p states /\ MEM q (opc_shared l r p) ==> MEM (opc_step l r p q) states
End
Definition opc_basis_def:
  opc_basis states l r entry = fc_close (opc_rules states l r) [entry]
End
Definition opc_check_def:
  opc_check states l r entry = EVERY (opc_local l r) (opc_basis states l r entry)
End
Triviality opc_rule:
  MEM (b,h) (opc_rules states l r) <=>
  ?p q. MEM p states /\ MEM q (opc_shared l r p) /\ b = [p] /\ h = opc_step l r p q
Proof simp[opc_rules_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED
Triviality opc_closed:
  fc_closed (opc_rules states l r) P <=>
  !p q. MEM p states /\ P p /\ MEM q (opc_shared l r p) ==> P (opc_step l r p q)
Proof
  simp[fc_closed_def,opc_rule,PULL_EXISTS] >> metis_tac[]
QED
Triviality opc_base[simp]:
  MEM entry (opc_basis states l r entry)
Proof simp[opc_basis_def] >> metis_tac[fc_least_closure,MEM]
QED
Triviality opc_under:
  P entry /\ (!p q. MEM p states /\ P p /\ MEM q (opc_shared l r p) ==> P (opc_step l r p q)) ==>
  !z. MEM z (opc_basis states l r entry) ==> P z
Proof
  strip_tac >> `fc_closed (opc_rules states l r) P` by simp[opc_closed] >>
  `EVERY P (fc_close (opc_rules states l r) [entry])`
    by metis_tac[fc_least_closure,EVERY_DEF] >>
  fs[EVERY_MEM,opc_basis_def]
QED
Triviality opc_basis_roster:
  MEM entry states /\ opc_roster states l r ==>
  !p. MEM p (opc_basis states l r entry) ==> MEM p states
Proof
  strip_tac >> ho_match_mp_tac opc_under >> fs[opc_roster_def]
QED
Triviality opc_basis_child:
  MEM p states /\ MEM p (opc_basis states l r entry) /\ MEM q (opc_shared l r p) ==>
  MEM (opc_step l r p q) (opc_basis states l r entry)
Proof
  `fc_closed (opc_rules states l r) (λz. MEM z (opc_basis states l r entry))`
    by metis_tac[fc_least_closure,opc_basis_def] >>
  fs[opc_closed] >> metis_tac[]
QED

Theorem opc_every_depth:
  MEM entry states /\ opc_roster states l r ==>
  (opc_check states l r entry <=> !n. opc_safe n l r entry)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `!n p. MEM p (opc_basis states l r entry) ==> opc_safe n l r p` suffices_by simp[] >>
      Induct
      >- (PairCases >> fs[opc_check_def,EVERY_MEM,opc_safe_def,FORALL_PROD,opc_local_def] >>
          metis_tac[]) >>
      fs[opc_check_def,EVERY_MEM] >> rpt strip_tac >> simp[opc_safe_def,EVERY_MEM] >>
      metis_tac[opc_basis_roster,opc_basis_child]) >>
  strip_tac >>
  `!p. MEM p (opc_basis states l r entry) ==> !n. opc_safe n l r p` by
    (ho_match_mp_tac opc_under >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
     qpat_x_assum `!n. opc_safe n l r p` (qspec_then `SUC n` mp_tac) >>
     simp[opc_safe_def,EVERY_MEM]) >>
  simp[opc_check_def,EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!p. MEM p _ ==> _` (qspec_then `e` mp_tac) >> simp[] >>
  disch_then (qspec_then `SUC 0` mp_tac) >> simp[opc_safe_def]
QED

(* No caller horizon is supplied to the checker. A finite closed roster
   of possible paired controls bounds the saturation. The two machines
   may have different private control types. *)
Theorem opc_all_callers:
  MEM (x,y) states /\ opc_roster states l r ==>
  (opc_check states l r (x,y) <=>
   !asks. ojd_play asks (l.opc_menu o ojs_pc l.opc_next x)
                       (l.opc_read o ojs_pc l.opc_next x)
                       (l.opc_finish o ojs_pc l.opc_next x) [] =
          ojd_play asks (r.opc_menu o ojs_pc r.opc_next y)
                       (r.opc_read o ojs_pc r.opc_next y)
                       (r.opc_finish o ojs_pc r.opc_next y) [])
Proof
  strip_tac >> asm_simp_tac bool_ss [opc_every_depth] >>
  simp_tac bool_ss [GSYM (SIMP_RULE bool_ss [ojs_pc_def,FOLDL]
       (Q.SPECL [`n`,`[]`] opc_specialize)),opm_all] >>
  metis_tac[LESS_EQ_REFL]
QED

Triviality opc_drop:
  !n p. opc_safe (SUC n) l r p ==> opc_safe n l r p
Proof
  Induct >- (PairCases >> simp[opc_safe_def,opc_local_def]) >>
  simp[opc_safe_def,EVERY_MEM] >> metis_tac[]
QED
Triviality opc_found:
  !xs row. FIND P xs = SOME row ==> MEM row xs /\ P row
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED
Triviality opc_fuel:
  !k rules facts.
    (!b h. MEM (b,h) rules ==>
      ?p q. b = [p] /\ MEM q (opc_shared l r p) /\ h = opc_step l r p q) /\
    EVERY (opc_safe (SUC k) l r) facts ==>
    EVERY (opc_local l r) (fc_saturate k rules facts)
Proof
  Induct >- (simp[fc_saturate_def,EVERY_MEM,opc_safe_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `FIND (fc_enabled facts) rules`
  >- (simp[fc_saturate_def,EVERY_MEM] >> fs[EVERY_MEM,opc_safe_def] >> metis_tac[]) >>
  Cases_on `x` >> rename1 `FIND _ _ = SOME (body,next)` >> simp[fc_saturate_def] >>
  `MEM (body,next) rules /\ fc_enabled facts (body,next)` by metis_tac[opc_found] >>
  `?p q. body = [p] /\ MEM q (opc_shared l r p) /\ next = opc_step l r p q` by metis_tac[] >>
  `MEM p facts` by gvs[fc_enabled_def] >>
  `opc_safe (SUC (SUC k)) l r p` by metis_tac[EVERY_MEM] >>
  `opc_safe (SUC k) l r next` by
    (qpat_x_assum `opc_safe (SUC (SUC k)) _ _ _` mp_tac >>
     pure_once_rewrite_tac[opc_safe_def] >> asm_simp_tac bool_ss [EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `!rules facts. _` irule >> conj_tac
  >- (simp[MEM_FILTER] >> metis_tac[]) >>
  simp[EVERY_MEM] >> rpt strip_tac >> irule opc_drop >> metis_tac[EVERY_MEM]
QED

(* Each fired unary rule spends one unit of saturation fuel and costs one
   common command. One more probe can expose the final menu mismatch. *)
Theorem opc_horizon:
  MEM entry states /\ opc_roster states l r ==>
  (opc_check states l r entry <=>
   opc_safe (SUC (LENGTH (opc_rules states l r))) l r entry)
Proof
  strip_tac >> eq_tac >- metis_tac[opc_every_depth] >>
  strip_tac >> simp[opc_check_def,opc_basis_def,fc_close_def] >>
  irule opc_fuel >> simp[opc_rule,PULL_EXISTS] >> metis_tac[]
QED
