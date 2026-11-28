Theory conversionFunctionPackage
Ancestors
  conversionFunction conversionFunctionLinkSyntax openImage list option pair arithmetic combin

(* A closure and its argument arrive with independent capture addresses.
   Renaming only syntactic parameters would miss scripts in older closures. *)
Definition fcp_term_def:
  fcp_term f (FCVar i) = FCVar i /\
  fcp_term f (FCLam A b) = FCLam A (fcp_term f b) /\
  fcp_term f (FCApp a b) = FCApp (fcp_term f a) (fcp_term f b) /\
  fcp_term f (FCScript p) = FCScript (cfl_map f p) /\
  fcp_term f (FCAddr r) = FCAddr (cfl_map_ref f r) /\
  fcp_term f (FCDo r act) = FCDo (fcp_term f r) act /\
  fcp_term f (FCSeq p q) = FCSeq (fcp_term f p) (fcp_term f q) /\
  fcp_term f (FCIf r i v p q) = FCIf (fcp_term f r) i v (fcp_term f p) (fcp_term f q)
End

Definition fcp_mapval_def:
  fcp_mapval f (FCCode t) = FCCode (cfl_map f t) /\
  fcp_mapval f (FCAddress r) = FCAddress (cfl_map_ref f r) /\
  fcp_mapval f (FCClosure A b env) = FCClosure A (fcp_term f b) (fcp_env f env) /\
  fcp_env f [] = [] /\
  fcp_env f (v::vs) = fcp_mapval f v :: fcp_env f vs
End

Theorem fcp_env_map:
  !env. fcp_env f env = MAP (fcp_mapval f) env
Proof Induct >> simp[fcp_mapval_def]
QED

Theorem fcp_infer:
  !t G. fc_infer G (fcp_term f t) = fc_infer G t
Proof Induct >> simp[fc_infer_def,fcp_term_def]
QED

Theorem fcp_join:
  !p q. cfl_map f (cf_join p q) = cf_join (cfl_map f p) (cfl_map f q)
Proof Induct >> simp[cfl_map_def,cf_join_def]
QED

Theorem fcp_oe:
  oEL i xs = SOME v ==> oEL i (fcp_env f xs) = SOME (fcp_mapval f v)
Proof simp[fcp_env_map,oEL_EQ_EL,EL_MAP]
QED

val [evVar,evLam,evApp,evScript,evAddr,evDo,evSeq,evIf] = CONJUNCTS fc_eval_rules;

Theorem fcp_eval:
  !env t v. fc_eval env t v ==>
  fc_eval (fcp_env f env) (fcp_term f t) (fcp_mapval f v)
Proof
  ho_match_mp_tac fc_eval_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[fcp_mapval_def,fcp_term_def,cfl_map_def,fcp_join]
  >- metis_tac[evVar,fcp_oe]
  >- simp[evLam]
  >- metis_tac[evApp]
  >- simp[evScript]
  >- simp[evAddr]
  >- metis_tac[evDo]
  >- metis_tac[evSeq]
  >> metis_tac[evIf]
QED

Theorem fcp_apply_map:
  fc_apply fn arg result ==>
  fc_apply (fcp_mapval f fn) (fcp_mapval f arg) (fcp_mapval f result)
Proof
  rw[fc_apply_def] >> simp[fcp_mapval_def] >> drule fcp_eval >>
  simp[fcp_mapval_def]
QED

Definition fcp_apply_def:
  fcp_apply (fp,fn) (xp,arg) (pool,v) <=>
    pool = fp ++ xp /\ fc_apply fn (fcp_mapval ($+ (LENGTH fp)) arg) v
End

(* Each slot in the argument's own pool has the same target frame as it did
   before application, even if the function also used its slot zero. *)
Definition fcp_embeds_def:
  fcp_embeds f xs ys <=> !i. i < LENGTH xs ==>
    f i < LENGTH ys /\ oi_fetch ys (f i) = oi_fetch xs i
End

Theorem fcp_pair_pools:
  fcp_embeds I fp (fp ++ xp) /\ fcp_embeds ($+ (LENGTH fp)) xp (fp ++ xp)
Proof
  rw[fcp_embeds_def,cfl_fetch_append] >> simp[] >> decide_tac
QED

Theorem fcp_lookup:
  fcp_embeds f pool pool' /\ cfl_valid (LENGTH pool) r ==>
  cfl_lookup live pool' (cfl_map_ref f r) = cfl_lookup live pool r
Proof
  Cases_on `r` >> simp[cfl_map_ref_def,cfl_lookup_def,fcp_embeds_def]
QED
