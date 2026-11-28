Theory holeFrameExample
Ancestors
  holeFrame dependentRepairAtlasWitness dependentRepairWorker list

(* Concrete saved call. The selected fresh callback returns a sealed reply of
   type Ground(2+source-port,x+1), over the clock of the two-swap run. *)
Definition hf_saved_def:
  hf_saved = case daw_frame [T;T] 7 31 of DRWCall _ _ _ _ q => q
End

Theorem hf_sparse_snapshot:
  hf_snapshot 1 [1] [] hf_saved HFFinish NONE (SOME 31) =
    SOME ([SOME 1; SOME 7; SOME 0; SOME 0; SOME 7; NONE; NONE; SOME 31; SOME 31; SOME 31],
          [HFNeedWarrant; HFProve (2,7,31)]) /\
  hf_snapshot 1 [1] [(2,7,31)] hf_saved HFFinish (SOME 20) (SOME 31) =
    SOME (MAP SOME [1;7;0;0;7;20;20;31;31;31],[HFProve (0,7,20)]) /\
  hf_release (hf_snapshot 1 [1] [(2,7,31)] hf_saved HFIncoming NONE (SOME 31)) =
    SOME [31;31] /\
  hf_release (hf_snapshot 1 [1] [(0,7,20)] hf_saved HFDispatch (SOME 20) NONE) =
    SOME [7;0;0;7;20;20] /\
  hf_run 1 1 [1] [(2,7,31)] hf_saved 20 31 = [6;1;0;7;20] /\
  hf_run 1 1 [1] [(2,7,31);(0,7,20)] hf_saved 20 31 =
    [1;7;0;0;7;20;20;31;31;31]
Proof EVAL_TAC
QED
