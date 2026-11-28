Theory scopedFamilyTelescope
Ancestors scopedReplyFamily scopedOperationProgram residentChecker residentCalculus
          residentSource residentExpr list option pair arithmetic

(* Specializing a Sigma reply to an actual carrier value makes the rest of
   the reply an ordinary resident telescope. The type of each field and its
   designated witness both come from the evaluated family program. *)
Definition sft_types_def:
  sft_types [] = [] /\
  sft_types ((id,r,q,v)::rest) = RGround (RLit r) (RLit q) :: sft_types rest
End
Definition sft_values_def:
  sft_values [] = [] /\
  sft_values ((id,r,q,v)::rest) = RKnown r q v :: sft_values rest
End
Definition sft_telescope_def:
  sft_telescope ed q journal answer =
    case ed of SFEdition A ver cs =>
      if sf_wf ed /\ LENGTH q = 7 /\ so_value A answer /\ EVERY (\row. LENGTH row = 8) journal
      then OPTION_MAP (\slots. (slots,sft_types slots,sft_values slots))
                      (sf_require ((q ++ [answer])::journal) cs)
      else NONE
End

Theorem sft_check_args:
  !slots. rc_check_args (rc_admits facts) [] (sft_types slots) (sft_values slots) <=>
          !t. MEM t (MAP SND slots) ==> MEM t facts
Proof
  Induct >- simp[sft_types_def,sft_values_def,rc_check_args_def] >>
  Cases >> Cases_on `r` >> Cases_on `r'` >>
  simp[sft_types_def,sft_values_def,rc_check_args_def,rc_infer_def,rc_admits_def] >>
  metis_tac[]
QED

Theorem sft_paid_is_inhabited:
  sf_gate fs ed q (q ++ [answer]) journal = SFPaid slots <=>
  sft_telescope ed q journal answer = SOME (slots,sft_types slots,sft_values slots) /\
  rc_check_args (rc_admits fs) [] (sft_types slots) (sft_values slots)
Proof
  Cases_on `ed` >> rename1 `SFEdition A n cs` >>
  Cases_on `sf_require ((q ++ [answer])::journal) cs` >>
  simp[sf_gate_paid_iff,sft_telescope_def,sft_check_args] >> rw[] >> gvs[] >> metis_tac[]
QED

Definition sft_clock_family_def:
  sft_clock_family = SFEdition SONat 11
    [SFCase 41 (SFBool T) (SFLit 31) (SFAdd (SFJournal 0 6) (SFLit 1)) SFResult]
End

(* The outer request and reply are word-for-word identical. Different
   argument fields in the reached child receipt change the type of the
   continuation witness. Both specializations typecheck in a larger cut. *)
Theorem sft_equal_numbers_different_types:
  let q = [6;0;1;9;0;3;4];
      j7 = [[9;0;0;10;0;6;7;5]];
      j9 = [[9;0;0;10;0;6;9;5]];
      a = [(41,31,8,88)]; b = [(41,31,10,88)]
  in
    sft_telescope sft_clock_family q j7 88 = SOME (a,[RGround (RLit 31) (RLit 8)],[RKnown 31 8 88]) /\
    sft_telescope sft_clock_family q j9 88 = SOME (b,[RGround (RLit 31) (RLit 10)],[RKnown 31 10 88]) /\
    sf_gate [(31,8,88)] sft_clock_family q (q ++ [88]) j7 = SFPaid a /\
    sf_gate [(31,8,88)] sft_clock_family q (q ++ [88]) j9 = SFWait b [(31,10,88)] /\
    sf_gate [(31,8,88);(31,10,88)] sft_clock_family q (q ++ [88]) j9 = SFPaid b
Proof EVAL_TAC
QED

(* The operand VM uses naturals for both sorts. Static family formation
   guarantees that a successful Boolean guard only returns 0 or 1. *)
Theorem sft_operand_preservation:
  !A n. sf_type e = SOME A /\ sf_eval env e = SOME n ==> so_value A n
Proof
  Induct_on `e` >> rpt gen_tac >>
  simp[sf_type_def,sf_eval_def,sf_lower_def,interpret_def] >>
  BasicProvers.every_case_tac >> gvs[sf_eval_def,so_value_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(),so_value_def] >> metis_tac[]
QED
