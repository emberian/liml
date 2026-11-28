Theory generativeMapComposition
Ancestors generativeMap generativeScopeOwnership generativeFrameWire generativeFrame list option arithmetic pair

(* Maps list the destination of every old de Bruijn slot, newest first.
   Identifying two old declarations is lawful if their owner edges map. *)
Definition gms_chain_def:
  gms_chain before after = MAP (gms_index after) before
End

Theorem gms_chain_index:
  i < LENGTH before ==>
  gms_index (gms_chain before after) i = gms_index after (gms_index before i)
Proof simp[gms_chain_def,gms_index_el,EL_MAP]
QED

Theorem gms_chain_lift:
  i <= LENGTH before ==>
  gms_lift (gms_chain before after) i = gms_lift after (gms_lift before i)
Proof Cases_on `i` >> simp[gms_lift_def,gms_chain_index]
QED

Theorem gms_lexical_owner_index:
  gf_lexical env /\ gf_at env i = SOME (GFName id a) ==> i = gms_owner env id
Proof
  strip_tac >> `i + SUC id = LENGTH env` by metis_tac[gf_lexical_def] >>
  simp[gms_owner_def] >> decide_tac
QED

Theorem gms_checked_owner_index:
  gf_scope rows [] = SOME env /\ gf_at env i = SOME (GFName id a) ==> i = gms_owner env id
Proof metis_tac[gf_scope_lexical,gms_lexical_owner_index]
QED

Theorem gms_owner_chain:
  gf_lexical mid /\ LENGTH before = LENGTH env /\
  gf_at env (gms_owner env i) = SOME (GFName i a) /\
  gf_at mid (gms_index before (gms_owner env i)) = SOME (GFName j b) /\
  gf_at dst (gms_index after (gms_owner mid j)) = SOME (GFName k c) ==>
  gf_at dst (gms_index (gms_chain before after) (gms_owner env i)) = SOME (GFName k c)
Proof
  strip_tac >>
  `gms_index before (gms_owner env i) = gms_owner mid j` by metis_tac[gms_lexical_owner_index] >>
  `gms_owner env i < LENGTH before` by metis_tac[gms_at_bound] >>
  simp[gms_chain_index]
QED

Theorem gms_aligned_chain:
  gf_lexical mid /\ LENGTH before = LENGTH env /\
  gms_aligned env mid before s t /\ gms_aligned mid dst after t u ==>
  gms_aligned env dst (gms_chain before after) s u
Proof
  Cases_on `s` >> Cases_on `t` >> Cases_on `u` >> simp[gms_aligned_def] >>
  metis_tac[gms_owner_chain]
QED

Theorem gms_chain_fits:
  gf_lexical mid /\ gms_fits env mid before /\ gms_fits mid dst after ==>
  gms_fits env dst (gms_chain before after)
Proof
  simp[gms_fits_exact] >> strip_tac >> conj_tac >- simp[gms_chain_def] >>
  rpt strip_tac >>
  `?s t. gf_at env i = SOME s /\ gf_at mid (gms_index before i) = SOME t /\
     gms_aligned env mid before s t` by metis_tac[] >>
  `gms_index before i < LENGTH mid` by metis_tac[gms_at_bound] >>
  `?u. gf_at dst (gms_index after (gms_index before i)) = SOME u /\
     gms_aligned mid dst after t u` by metis_tac[option_CLAUSES] >>
  metis_tac[gms_aligned_chain,gms_chain_index]
QED

Theorem gms_reindex_chain:
  gf_compile env k p d c = SOME plan /\ LENGTH before = LENGTH env ==>
  gms_reindex after second last
    (gms_reindex before first middle (k,p,d,c,h,path,rows)) =
  gms_reindex (gms_chain before after) (first ++ second) last (k,p,d,c,h,path,rows)
Proof
  strip_tac >> imp_res_tac gms_compile_bounds >>
  simp[gms_reindex_def,gms_chain_index,gms_chain_lift,APPEND_ASSOC]
QED

Theorem gms_from_to:
  gms_specialize m suffix target (k,p,d,c,h,path,rows) = SOME image <=>
  ?env dst plan moved. gf_scope rows [] = SOME env /\ gf_scope target [] = SOME dst /\
    gf_compile env k p d c = SOME plan /\ gms_fits env dst m /\
    gf_compile dst (gms_index m k) (gms_index m p) (gms_lift m d) (gms_lift m c) = SOME moved /\
    image = gms_reindex m suffix target (k,p,d,c,h,path,rows)
Proof
  rw[gms_specialize_def] >> BasicProvers.every_case_tac >> gvs[IS_SOME_EXISTS] >>
  metis_tac[option_CLAUSES]
QED

(* The intermediate map is checked over all its declarations, including ones
   which did not come from the original source. If both maps are accepted,
   the direct specialization returns the *same bytes*, path suffix included. *)
Theorem gms_specialize_chain:
  !im between result.
    gms_specialize m first middle im = SOME between /\
    gms_specialize n second last between = SOME result ==>
    gms_specialize (gms_chain m n) (first ++ second) last im = SOME result
Proof
  simp[FORALL_PROD] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `gms_specialize m _ _ _ = _` (strip_assume_tac o REWRITE_RULE[gms_from_to]) >>
  gvs[gms_reindex_def] >>
  fs[gms_from_to] >> gvs[gms_reindex_def] >>
  `gf_lexical dst` by metis_tac[gf_scope_lexical] >>
  imp_res_tac gms_chain_fits >> imp_res_tac gms_compile_bounds >>
  fs[gms_fits_exact] >>
  simp[gms_chain_index,gms_chain_lift,APPEND_ASSOC] >>
  metis_tac[]
QED

(* Final issuance and every subsequent independent delivery see the same
   input under the two reconstructions, including a changed grant table. *)
Theorem gms_chain_resume:
  gms_specialize m first middle im = SOME between /\
  gms_specialize n second last between = SOME final ==>
  OPTION_MAP (λx. gfw_wire (1::reply::(gfw_put_rows current ++ gfw_issue issued x)))
    (gms_specialize (gms_chain m n) (first ++ second) last im) =
  SOME (gfw_wire (1::reply::(gfw_put_rows current ++ gfw_issue issued final)))
Proof strip_tac >> drule_all gms_specialize_chain >> simp[]
QED

Theorem gms_identity_at:
  i < n ==> gms_index (GENLIST I n) i = i
Proof simp[gms_index_el,EL_GENLIST]
QED

Theorem gms_identity_lift:
  i <= n ==> gms_lift (GENLIST I n) i = i
Proof Cases_on `i` >> simp[gms_lift_def,gms_identity_at]
QED

Theorem gms_identity_fits:
  gf_scope rows [] = SOME env ==> gms_fits env env (GENLIST I (LENGTH env))
Proof
  simp[gms_fits_exact,gms_identity_at] >> rpt strip_tac >>
  `gf_at env i = SOME (EL i env)` by simp[gms_at_el] >>
  qexists_tac `EL i env` >> qexists_tac `EL i env` >> simp[] >>
  Cases_on `EL i env` >> simp[gms_aligned_def] >>
  imp_res_tac gf_scope_ticket_owner_index >> fs[gf_select_exact,gms_owner_def] >>
  metis_tac[gms_identity_at,gms_at_bound]
QED

Theorem gms_identity_specialize:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan ==>
  gms_specialize (GENLIST I (LENGTH env)) [] rows (k,p,d,c,h,path,rows) =
    SOME (k,p,d,c,h,path,rows)
Proof
  strip_tac >> imp_res_tac gms_compile_bounds >>
  simp[gms_specialize_def,gms_identity_fits,gms_reindex_def,gms_identity_at,gms_identity_lift]
QED
