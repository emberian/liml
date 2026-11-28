Theory interactionFoliationMachine
Ancestors interactionFoliationProbe interactionResidentMount interactionResidentLaws interactionResident list alist option pair

(* The compiler may use any closed enumeration of reachable residuals.
   A state is the ordered list of still armed external port names. *)
Definition ifm_after_def:
  ifm_after g live a = FILTER (λv. g a <> g v) live
End

Theorem ifm_residual:
  MEM a live ==> (!v. MEM v (ifm_after g live a) <=> ifp_fire g (λv. MEM v live) a v)
Proof simp[ifm_after_def,ifp_fire_def,MEM_FILTER] >> metis_tac[]
QED

Definition ifm_port_def:
  ifm_port name live = RRPort name T (MAP (λa. (a,0)) live)
End

Definition ifm_send_def:
  ifm_send g name live (RRMsg request a body) =
    if request = ifm_port name live /\ MEM a live /\ body = []
    then SOME (ifm_after g live a) else NONE
End

Definition ifm_edges_def:
  ifm_edges g index live = MAP (λa. (a,0n,index (ifm_after g live a))) live
End

Definition ifm_node_def:
  ifm_node g name index live = RRNode name T (ifm_edges g index live)
End

Definition ifm_code_def:
  ifm_code g name index states = MAP (ifm_node g name index) states
End

Definition ifm_closed_def:
  ifm_closed g index states <=>
    states <> [] /\ (!live. MEM live states ==>
      ALL_DISTINCT live /\ index live < LENGTH states /\ EL (index live) states = live /\
      (!a. MEM a live ==> MEM (ifm_after g live a) states))
End

Triviality ifm_lookup:
  !keys. ALOOKUP (MAP (λa. (a,0n,index (ifm_after g live a))) keys) tag =
    if MEM tag keys then SOME (0,index (ifm_after g live tag)) else NONE
Proof Induct >- simp[] >> gen_tac >> Cases_on `h = tag` >> gvs[]
QED

Theorem ifm_signature:
  rr_signature (ifm_node g name index live) = ifm_port name live
Proof simp[ifm_node_def,ifm_edges_def,ifm_port_def,rr_signature_def,MAP_MAP_o,combinTheory.o_DEF]
QED

Theorem ifm_reply:
  rr_reply (ifm_node g name index live) msg = OPTION_MAP index (ifm_send g name live msg)
Proof
  Cases_on `msg` >> PURE_REWRITE_TAC[rr_reply_def,ifm_signature,ifm_send_def] >>
  simp[ifm_node_def,ifm_edges_def,ifm_lookup] >> rw[] >> gvs[]
QED

Theorem ifm_compiled_node:
  ifm_closed g index states /\ MEM live states ==>
  oEL (index live) (ifm_code g name index states) = SOME (ifm_node g name index live)
Proof
  rw[ifm_closed_def,oEL_THM,ifm_code_def] >>
  fs[EL_MAP] >> metis_tac[EL_MAP]
QED

Theorem ifm_preserves_residuals:
  ifm_closed g index states ==>
    irm_implements (λs. SOME (ifm_port name s)) (ifm_send g name)
      (λs. MEM s states) index (ifm_code g name index states)
Proof
  rw[irm_implements_def] >>
  imp_res_tac ifm_compiled_node >>
  fs[rr_offer_def,rr_advance_def,ifm_signature,ifm_reply,ifm_closed_def,ifm_code_def] >>
  Cases_on `msg` >> fs[ifm_send_def] >> gvs[AllCaseEqs()]
QED

Theorem ifm_admitted_code:
  ifm_closed g index states ==> rr_valid (ifm_code g name index states)
Proof
  simp[ifm_closed_def,ifm_code_def,rr_valid_def,EVERY_MEM,MEM_MAP,ifm_node_def,
       rr_node_ok_def,ifm_edges_def,MAP_MAP_o,combinTheory.o_DEF] >>
  rw[] >> gvs[rr_node_ok_def,MAP_MAP_o,combinTheory.o_DEF,EVERY_MAP,EVERY_MEM] >> metis_tac[]
QED
