Theory circleWarrantContinuation
Ancestors circleTransportWarrant circleTransport circleTransportClaim vatWire calculusWire
          residentChecker residentCalculus list option pair arithmetic

(* Newest first: all projected numbers, their Ground binders, the local root.
   When declaring a Ground binder, its root is beneath the remaining witnesses. *)
Definition cwc_ground_types_def:
  cwc_ground_types ([]:(num # num # num) list) = [] /\
  cwc_ground_types ((r,key,reading)::rest) =
    RGround (RVar (LENGTH rest)) (RLit key) :: cwc_ground_types rest
End

Definition cwc_context_def:
  cwc_context rows = REPLICATE (LENGTH rows) RNat ++ cwc_ground_types rows ++ [RNat]
End

Definition cwc_arguments_def:
  cwc_arguments root rows =
    MAP (\(r,key,reading). RLit reading) rows ++
    MAP (\(r,key,reading). RKnown r key reading) rows ++ [RLit root]
End

Definition cwc_packet_def:
  cwc_packet root rows body A B =
    20 :: rc_inst_packet rows [] (cwc_context rows) (cwc_arguments root rows) body A B
End

(* The callback receives just its observed rows, after these have all been
   admitted against the receiving vat's full current cut. *)
Definition cwc_judge_def:
  cwc_judge fs r law z path claims body A B =
    if ctw_ground_holes fs r law z path claims = [] then
      SOME (vat_wire (cwc_packet r (MAP (ctw_ground_row r law z path claims) claims) body A B))
    else NONE
End

Theorem cwc_all_current:
  ctw_ground_holes fs r law z path claims = [] <=>
  !t. MEM t (MAP (ctw_ground_row r law z path claims) claims) ==> MEM t fs
Proof
  simp[ctw_ground_holes_def,FILTER_EQ_NIL,EVERY_MEM,MEM_MAP] >>
  metis_tac[]
QED

Theorem cwc_callback_accepted:
  cwc_judge fs r law z path claims body A B = SOME [1;v] <=>
  let rows = MAP (ctw_ground_row r law z path claims) claims;
      args = cwc_arguments r rows
  in (!t. MEM t rows ==> MEM t fs) /\
     rc_inst_check rows [] (cwc_context rows) args body A B /\
     rc_eval (K 0) (rc_sub (rc_list_sub args) body) = v
Proof
  simp[cwc_judge_def,cwc_packet_def,wire_contextual_run,cwc_all_current,
       rc_run_inst_exact,COND_RAND,COND_RATOR]
QED

(* Donating exactly what the current cut lacks reaches the original authored
   callback with the receiving telescope. Its own typing judgment still runs. *)
Theorem cwc_repair_with_exact_holes:
  cwc_judge (fs ++ ctw_ground_holes fs r law z path claims) r law z path claims body A B =
    SOME (vat_wire (cwc_packet r (MAP (ctw_ground_row r law z path claims) claims) body A B))
Proof simp[cwc_judge_def,ctw_donating_exactly_the_holes]
QED

Theorem cwc_callback_ground:
  cwc_judge fs r law z path claims body A (RGround (RLit r) (RLit k)) = SOME [1;v] ==>
  MEM (r,k,v) (MAP (ctw_ground_row r law z path claims) claims) /\ MEM (r,k,v) fs
Proof
  rw[cwc_judge_def,cwc_packet_def,wire_contextual_run,AllCaseEqs()] >>
  drule rc_run_ground_receipt >> simp[rc_eval_def] >>
  metis_tac[cwc_all_current]
QED

Theorem cwc_first_slot_injective:
  MEM x xs /\ MEM y xs /\ THE (INDEX_OF x xs) = THE (INDEX_OF y xs) ==> x = y
Proof
  Cases_on `INDEX_OF x xs` >> Cases_on `INDEX_OF y xs` >>
  fs[INDEX_OF_eq_NONE,INDEX_OF_eq_SOME] >> metis_tac[]
QED

(* Even arbitrary callback code returning a particular Ground binder must
   produce that binder's precise receiving observation. Repeated readings
   share a fact and cannot grant another value through the same ordinal. *)
Theorem cwc_callback_selected_observation:
  MEM km claims /\
  cwc_judge fs r law z path claims body A
    (RGround (RLit r) (RLit (THE (INDEX_OF km claims)))) = SOME [1;v] ==>
  v = ctw_observation_key (SND km) (ct_act law (TAKE (FST km) path) z)
Proof
  strip_tac >> drule cwc_callback_ground >>
  simp[MEM_MAP,ctw_ground_row_def] >> metis_tac[cwc_first_slot_injective]
QED

Theorem cwc_two_vat_ground_example:
  let claims = [(1,0);(1,0);(1,3);(3,0)];
      path = [CPos 3; CNeg 3; CPos 1; CPos 0];
      body = RVar 4; A = RGround (RVar 8) (RLit 0);
      local_result = (\r. RGround (RLit r) (RLit 0));
      run = (\fs r law. cwc_judge fs r law (CPos 1) path claims body A (local_result r))
  in run [(91,0,8);(91,2,1);(91,3,2)] 91 F = SOME [1;8] /\
     run [(53,0,8);(53,2,1);(53,3,2)] 53 T = NONE /\
     run [(53,0,3);(53,2,1);(53,3,2)] 53 T = SOME [1;3] /\
     run [(53,0,3);(53,3,2)] 53 T = NONE
Proof
  simp[cwc_judge_def,cwc_packet_def,wire_contextual_run] >> EVAL_TAC
QED
