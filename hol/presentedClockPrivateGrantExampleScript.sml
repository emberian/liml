Theory presentedClockPrivateGrantExample
Ancestors observationPrivateMenu observationJointDialogue presentedClockReadbackMemoryExample
          presentedClockComparisonMemory presentedClockStreaming list pair option

(* The first command opens a session. At berth C the concealed alarm bit
   then grants one of two commands, while every successful reply uses
   only the old public berth reader. *)
Datatype:
  ppg_command = PPGOpen | PPGStamp | PPGClear
End
Definition ppg_menu_def:
  ppg_menu site past =
    if NULL past then [PPGOpen]
    else if pme_alarm (pcr_eval pme_chart (pme_probe PMEC) site)
         then [PPGStamp] else [PPGClear]
End
Definition ppg_reply_def:
  ppg_reply site (past:(ppg_command # bool) list) (q:ppg_command) =
    pme_at_a (pcr_eval pme_chart (pme_probe PMEC) site)
End

Theorem ppg_old_key:
  pcsk_rep pme_sites [0;1] pme_chart pme_at_a (PMEC,T) =
  pcsk_rep pme_sites [0;1] pme_chart pme_at_a (PMEC,F)
Proof simp[pme_keys]
QED
Theorem ppg_fixed_menu:
  ojd_same n menu (ppg_reply (PMEC,T)) (K ()) (ppg_reply (PMEC,F)) (K ()) past
Proof
  `ppg_reply (PMEC,T) = ppg_reply (PMEC,F)` by (simp[FUN_EQ_THM,ppg_reply_def] >> EVAL_TAC) >>
  simp[ojd_all_continuations]
QED

Theorem ppg_shortest:
  opm_same 1 (ppg_menu (PMEC,T)) (ppg_reply (PMEC,T)) (K ())
             (ppg_menu (PMEC,F)) (ppg_reply (PMEC,F)) (K ()) [] /\
  ~opm_same 2 (ppg_menu (PMEC,T)) (ppg_reply (PMEC,T)) (K ())
              (ppg_menu (PMEC,F)) (ppg_reply (PMEC,F)) (K ()) []
Proof EVAL_TAC
QED
Theorem ppg_probe:
  ojd_play (opm_script [PPGOpen;PPGStamp]) (ppg_menu (PMEC,T)) (ppg_reply (PMEC,T)) (K ()) [] =
    ([(PPGOpen,T);(PPGStamp,T)],()) /\
  ojd_play (opm_script [PPGOpen;PPGStamp]) (ppg_menu (PMEC,F)) (ppg_reply (PMEC,F)) (K ()) [] =
    ([(PPGOpen,T)],())
Proof EVAL_TAC
QED

(* A receipt for Stamp fixes one world. A later Clear grant cannot come
   from the other world while retaining that same paid journal. *)
Theorem ppg_paid_prefix:
  opm_origins ppg_menu ppg_reply FST PMEC [(PMEC,F);(PMEC,T)]
    [(PPGOpen,T);(PPGStamp,T)] = [(PMEC,T)] /\
  opm_origins ppg_menu ppg_reply FST PMEC [(PMEC,F);(PMEC,T)]
    [(PPGOpen,T);(PPGStamp,T);(PPGClear,T)] = [] /\
  MEM PPGClear (ppg_menu (PMEC,F) [(PPGOpen,T);(PPGStamp,T)])
Proof EVAL_TAC
QED
