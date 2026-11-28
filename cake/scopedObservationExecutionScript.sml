Theory scopedObservationExecution
Ancestors scopedObservationReader scopedObservationImage scopedObservationTable
          scopedOperationExecution scopedOperationProgram observerRefoliation
          list alist option pair arithmetic

(* Use the separately pinned turn journal, program, context and options for
   each side. Only a completed natural-valued run yields a Candle table
   cell. soe_terms obtains scalar results from the vat opcode-8 packet. *)
Definition soi_audit_def:
  soi_audit eval left lj lp xs right rj rp ys =
    soi_compare (soi_read eval left lj lp) xs (soi_read eval right rj rp) ys
End

Theorem soi_read_native:
  EVERY (λr. LENGTH r = 8) journal ==>
  soi_read soe_terms context journal p = soi_read so_terms context journal p
Proof
  rw[FUN_EQ_THM,soi_read_def] >>
  simp[soe_program_exact,GSYM so_run_def]
QED

Theorem soi_audit_native:
  EVERY (λr. LENGTH r = 8) lj /\ EVERY (λr. LENGTH r = 8) rj ==>
  soi_audit soe_terms left lj lp xs right rj rp ys =
  soi_audit so_terms left lj lp xs right rj rp ys
Proof simp[soi_audit_def,soi_read_native]
QED

(* The exact contract for a source-to-Candle handoff on one checked
   journal. Rows retain duplicate candidates and the exact active program
   may inspect both the candidate's ordinal and its owner's context. *)
Theorem soi_native_table_exact:
  EVERY (λr. LENGTH r = 8) journal ==>
  (soi_table (soi_read soe_terms (SOIContext w b rev e label) journal p) xs = SOME rows <=>
   LENGTH rows = LENGTH xs /\ !i. i < LENGTH xs ==>
    FST (EL i rows) = EL i xs /\
    so_run [b;EL i xs;e;label;i;rev;w] journal [] p = SOValue SONat (SND (EL i rows)) /\
    SND (EL i rows) < 2 ** 64)
Proof strip_tac >> simp[soi_table_at,soi_read_exact,soi_cells_def,soe_program_exact]
QED

Theorem soi_native_residual:
  soi_audit soe_terms left lj lp xs right rj rp ys = SOME (lt,rt,added,lost) /\
  EVERY (λr. LENGTH r = 8) lj /\ EVERY (λr. LENGTH r = 8) rj /\
  soi_agrees (soi_read so_terms left lj lp) xs f /\
  soi_agrees (soi_read so_terms right rj rp) ys g ==>
  set added = oro_new (oro_support f (soi_reached xs)) (oro_support g (soi_reached ys)) /\
  set lost = oro_new (oro_support g (soi_reached ys)) (oro_support f (soi_reached xs)) /\
  ALL_DISTINCT added /\ ALL_DISTINCT lost
Proof
  strip_tac >> qpat_x_assum `soi_audit _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[soi_audit_def,soi_read_native] >> metis_tac[soi_dual_residual]
QED

(* _graphs obtains both journal banks from the same admitted image of
   turns, indexing them with each ticket's own one-based revision. Each
   claim table is looked up using that ticket's chosen case label. *)
Definition soi_cut_def:
  soi_cut journals (SOIContext w b rev e label) cases =
    case rev of 0 => NONE | SUC i =>
      OPTION_BIND (oEL i journals) (λrows. OPTION_MAP (λxs. (rows,xs)) (ALOOKUP cases label))
End

Definition soi_replay_def:
  soi_replay eval journals left lc lp right rc rp =
    OPTION_BIND (soi_cut journals left lc) (λ(lj,xs).
      OPTION_BIND (soi_cut journals right rc) (λ(rj,ys).
        soi_audit eval left lj lp xs right rj rp ys))
End

Theorem soi_cut_exact:
  soi_cut journals (SOIContext w b rev e label) cases = SOME (rows,xs) <=>
   ?i. rev = SUC i /\ i < LENGTH journals /\ EL i journals = rows /\
       ALOOKUP cases label = SOME xs
Proof Cases_on `rev` >> simp[soi_cut_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,oEL_EQ_EL] >> metis_tac[]
QED

Theorem soi_parked_native:
  i < LENGTH journals /\ j < LENGTH journals /\ ALOOKUP lc l = SOME xs /\ ALOOKUP rc m = SOME ys /\
  EVERY (λr. LENGTH r = 8) (EL i journals) /\ EVERY (λr. LENGTH r = 8) (EL j journals) ==>
  soi_replay soe_terms journals (SOIContext w b (SUC i) e l) lc lp (SOIContext v c (SUC j) h m) rc rp =
  soi_audit so_terms (SOIContext w b (SUC i) e l) (EL i journals) lp xs
                     (SOIContext v c (SUC j) h m) (EL j journals) rp ys
Proof
  strip_tac >>
  `soi_cut journals (SOIContext w b (SUC i) e l) lc = SOME (EL i journals,xs) /\
   soi_cut journals (SOIContext v c (SUC j) h m) rc = SOME (EL j journals,ys)`
    by simp[soi_cut_exact] >>
  simp[soi_replay_def,soi_audit_native]
QED
