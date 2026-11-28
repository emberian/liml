Theory scopedObservationReader
Ancestors scopedOperationProgram list option pair arithmetic

(* The host binds inputs by lexical name. Candidate position is a separate
   coordinate: equal candidate values can have different observations at
   two positions in the same case. Evidence is the parked turn's journal. *)
Datatype:
  soi_context = SOIContext num num num num num
End

Definition soi_cells_def:
  soi_cells (SOIContext world branch revision epoch label) i (candidate:num) =
    [branch;candidate;epoch;label;i;revision;world]
End

(* Candle's finite word profile accepts a natural smaller than 2^64. A
   suspension, operand refusal, ill-typed result or overflow has no reading. *)
Definition soi_read_def:
  soi_read eval context journal program i candidate =
    case so_run_with eval (soi_cells context i candidate) journal [] program of
       SOValue SONat v => if v < 2 ** 64 then SOME v else NONE
     | _ => NONE
End

Theorem soi_read_exact:
  soi_read eval context journal program i candidate = SOME v <=>
  so_run_with eval (soi_cells context i candidate) journal [] program = SOValue SONat v /\
  v < 2 ** 64
Proof
  Cases_on `so_run_with eval (soi_cells context i candidate) journal [] program` >>
  simp[soi_read_def] >> Cases_on `s` >> simp[] >>
  Cases_on `n < 2 ** 64` >> simp[] >> metis_tac[]
QED
