Theory conversionFunctionValue
Ancestors conversionFunction list option pair arithmetic

(* Admission reconstructs the entire typing environment of a received
   closure by inspecting its captured values. Its domain annotation types
   the new argument; the codomain comes from checking its stored body. *)
Definition fc_value_type_def:
  fc_value_type (FCCode p) = SOME FCScriptTy /\
  fc_value_type (FCAddress r) = SOME FCAddrTy /\
  fc_value_type (FCClosure A body captured) =
    (case fc_value_types captured of NONE => NONE | SOME G =>
       OPTION_MAP (FCArrow A) (fc_infer (A::G) body)) /\
  fc_value_types [] = SOME [] /\
  fc_value_types (v::vs) =
    (case (fc_value_type v,fc_value_types vs) of
       (SOME A,SOME G) => SOME (A::G) | _ => NONE)
End

Theorem fc_received_closure:
  fc_value_type (FCClosure A body captured) = SOME T' <=>
    ?G B. fc_value_types captured = SOME G /\ fc_infer (A::G) body = SOME B /\
          T' = FCArrow A B
Proof simp[fc_value_type_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem fc_value_env:
  !vs G. fc_value_types vs = SOME G <=>
          LIST_REL (λv A. fc_value_type v = SOME A) vs G
Proof
  Induct >> Cases_on `G` >> simp[fc_value_type_def,AllCaseEqs()] >> metis_tac[]
QED

Triviality fc_value_lookup:
  fc_value_types env = SOME G /\ oEL i G = SOME A /\ oEL i env = SOME v ==>
    fc_value_type v = SOME A
Proof simp[fc_value_env,LIST_REL_EL_EQN,oEL_EQ_EL] >> metis_tac[]
QED

Theorem fc_value_preservation:
  !env term value. fc_eval env term value ==>
  !G A. fc_value_types env = SOME G /\ fc_infer G term = SOME A ==>
        fc_value_type value = SOME A
Proof
  ho_match_mp_tac fc_eval_ind >> rpt conj_tac >>
    rw[fc_infer_def,fc_value_type_def,AllCaseEqs()]
  >- metis_tac[fc_value_lookup]
  >> qpat_x_assum ‘∀G a. _ ⇒ ∃ctx. _’ (qspecl_then [‘G’,‘FCArrow A'' A'’] mp_tac)
  >> simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem fc_received_apply:
  fc_value_type f = SOME (FCArrow A B) /\ fc_value_type x = SOME A /\ fc_apply f x v ==>
  fc_value_type v = SOME B
Proof
  rw[fc_apply_def] >> gvs[fc_received_closure] >>
  ‘fc_value_types (x::captured) = SOME (A::G)’ by simp[fc_value_type_def] >>
  drule_all fc_value_preservation >> simp[]
QED
