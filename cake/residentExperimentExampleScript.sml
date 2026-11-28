Theory residentExperimentExample
Ancestors residentExperimentTranslation residentExperimentWire residentExperimentWords
          residentExperiment replyExperimentExample fieldCheckpointMergeExample
          replyProtocolObservation vatTranslation list

Definition rew_demo_def:
  rew_demo = [(0n,0n,(0n,7n),(0n,7n)); (1,3,(5,0),(0,99)); (2,4,(2,0),(1,0))]
End

Definition rew_start_def:
  rew_start = rew_save rew_demo 0 (0,0,0,0)
End

Definition rew_pause_def:
  rew_pause = rew_save rew_demo 2 (4,4,11,0)
End

Theorem rew_capture_left:
  rew_wire (rew_packet 2 rew_start [] fcm_base (remx_archive F [])) =
    rew_output [1] rew_pause [7] ((4,11,11)::fcm_base)
     [RPOOpen (RPOField NONE);RPOOpen (RPOField (SOME (4,11)));
      RPOOpen (RPOField (SOME (4,11)))]
Proof EVAL_TAC
QED

Theorem rew_move_refused:
  rew_wire (rew_packet 1 rew_pause [] fcm_base (remx_archive T [7])) =
    rew_output [4;8;15;11] rew_pause [] fcm_base [RPOOpen (RPOField (SOME (8,15)))]
Proof EVAL_TAC
QED

Theorem rew_move_repaired:
  rew_wire (rew_packet 1 rew_pause [] ((8,15,11)::fcm_base) (remx_archive T [7])) =
    rew_output [0] (rew_save rew_demo 3 (4,8,15,0)) [11] ((8,15,11)::fcm_base)
     [RPOOpen (RPOField (SOME (8,15))); RPOOpen (RPOResult (SOME (8,15)) 11)]
Proof EVAL_TAC
QED

Theorem rew_other_branch:
  rew_wire (rew_packet 3 rew_start [] fcm_base (remx_archive T [])) =
    rew_output [0] (rew_save rew_demo 3 (4,8,15,0)) [7;15] ((8,15,15)::fcm_base)
     [RPOOpen (RPOField NONE);RPOOpen (RPOField (SOME (8,15)));
      RPOOpen (RPOField (SOME (8,15))); RPOOpen (RPOResult (SOME (8,15)) 15)]
Proof EVAL_TAC
QED

Theorem translated_rew_rehydration:
  AppReturns (LIST_TYPE NUM (rew_packet 2 rew_start [] fcm_base (remx_archive F [])))
    rew_wire_v (LIST_TYPE NUM (rew_output [1] rew_pause [7] ((4,11,11)::fcm_base)
     [RPOOpen (RPOField NONE); RPOOpen (RPOField (SOME (4,11)));RPOOpen (RPOField (SOME (4,11)))])) /\
  AppReturns (LIST_TYPE NUM (rew_packet 1 rew_pause [] fcm_base (remx_archive T [7])))
    rew_wire_v (LIST_TYPE NUM (rew_output [4;8;15;11] rew_pause [] fcm_base [RPOOpen (RPOField (SOME (8,15)))])) /\
  AppReturns (LIST_TYPE NUM (rew_packet 1 rew_pause [] ((8,15,11)::fcm_base) (remx_archive T [7])))
    rew_wire_v (LIST_TYPE NUM (rew_output [0] (rew_save rew_demo 3 (4,8,15,0)) [11] ((8,15,11)::fcm_base)
     [RPOOpen (RPOField (SOME (8,15))); RPOOpen (RPOResult (SOME (8,15)) 11)]))
Proof metis_tac[translated_rew_wire,rew_capture_left,rew_move_refused,rew_move_repaired]
QED
