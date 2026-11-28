Theory holeFutureAutomaticComplete
Ancestors
  holeForecastPruningExact holeForecastPruning holeFutureWire holeFutureWords
  holeFutureCertificate holeFutureUniform holeProtocol holeDonation requestTransport
  residentCalculus rich_list list

(* A portable certificate that works fixes a residue at every valuation.
   Consequently the sender may change its seed as well as its addressing
   hints. The following word is the one constructed by POSITIVE_AUTO. *)
Definition hfx_auto_proof_def:
  hfx_auto_proof n G vs p slots =
    REPLICATE n 0n ++ hfp_branches (hp_compile G (MAP RLit vs) p slots)
End

Theorem hfx_check_new_seed:
  LENGTH seed = n /\ hfu_check n G env p slots base cert ==>
  let t = hp_compile G env p slots in
    hfu_check n G env p slots base (seed ++ hfp_branches t) /\
    hd_residue base (hp_pack (hp_run (rq_env seed) t)) =
    hd_residue base (hp_pack (hp_run (rq_env (TAKE n cert)) t))
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `hd_residue base (hp_pack (hp_run (rq_env seed) (hp_compile G env p slots))) =
   hd_residue base (hp_pack (hp_run (rq_env (TAKE n cert)) (hp_compile G env p slots)))`
     by metis_tac[hfu_check_sound] >>
  gvs[hfu_check_def,LET_THM,hfp_branches_def,TAKE_LENGTH_APPEND,DROP_LENGTH_APPEND,hfp_choices_complete] >> metis_tac[]
QED

Theorem hfx_auto_positive_iff:
  hfw_wire (hfw_packet base
    (hfw_archive 1 n G vs p slots (hfx_auto_proof n G vs p slots))) = 1::hfw_descriptor answer <=>
  ?proof. hfw_wire (hfw_packet base (hfw_archive 1 n G vs p slots proof)) = 1::hfw_descriptor answer
Proof
  eq_tac >- metis_tac[] >> rewrite_tac[hfw_positive_packet] >> strip_tac >>
  mp_tac (Q.INST [`seed` |-> `REPLICATE n 0n`, `env` |-> `MAP RLit vs`, `cert` |-> `proof`]
          (SIMP_RULE bool_ss [LET_THM] hfx_check_new_seed)) >>
  simp[hfx_auto_proof_def,LET_THM,hfc_view_compiled] >>
  `TAKE n (REPLICATE n 0n ++ hfp_branches (hp_compile G (MAP RLit vs) p slots)) = REPLICATE n 0n`
    by metis_tac[LENGTH_REPLICATE,TAKE_LENGTH_APPEND] >>
  gvs[]
QED
